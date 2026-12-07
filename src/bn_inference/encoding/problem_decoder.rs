use super::{Encoder, ProblemEncoder};
use crate::bn_inference::{
    PerturbationValue, PerturbedElement, SpaceValue, UpdateFunctionDefinition,
};
use crate::smt_solver::Solver;
use crate::smt_solver::utils::{
    FunctionApplications, IntFunction, collect_function_applications, decode_function,
    model_eval_bool,
};

use anyhow::anyhow;
use biodivine_lib_param_bn::{BooleanNetwork, FnUpdate, Regulation, RegulatoryGraph, VariableId};
use linked_hash_set::LinkedHashSet;
use std::collections::BTreeMap;
use z3::Model;

impl ProblemEncoder {
    /// Extract the valuation of variables in the given state according to the provided Z3 model.
    ///
    /// # Panics
    ///
    /// The state must exist in this [`ProblemEncoder`].
    pub fn decode_state(&self, state: &str, model: &Model) -> BTreeMap<VariableId, u32> {
        let atoms = self
            .state_atoms
            .get(state)
            .unwrap_or_else(|| panic!("Unknown state `{state}`."));
        atoms
            .iter()
            .map(|(var, ast)| {
                let eval = ast
                    .eval_as_constant(model)
                    .expect("Correctness violation: AST does not evaluate to a constant.");
                (*var, eval)
            })
            .collect()
    }

    /// Extract the value of each variable in the given space: `0` (`[0, 0]`), `1` (`[1, 1]`),
    /// or `*` (`[0, 1]`), and `None` for a variable that is empty in `model` (`low > high`; this
    /// cannot happen in a model of the solver, which asserts that no space is empty).
    ///
    /// This is *Boolean only* for now.
    ///
    /// Perturbations never change the space atoms, so under a perturbation the result is a trap
    /// space of the decoded update functions with the decoded perturbation applied
    /// ([`Self::decode_perturbation`]), not necessarily of the unperturbed network.
    ///
    /// # Panics
    ///
    /// The space must exist in this [`ProblemEncoder`].
    pub fn decode_space(
        &self,
        space: &str,
        model: &Model,
    ) -> BTreeMap<VariableId, Option<SpaceValue>> {
        let space = self
            .problem
            .get_space(space)
            .unwrap_or_else(|| panic!("Unknown space `{space}`."));
        let low = self.decode_state(space.low(), model);
        let high = self.decode_state(space.high(), model);

        low.into_iter()
            .map(|(variable, low)| {
                let space_value = match (low, high[&variable]) {
                    (0, 0) => Some(SpaceValue::Zero),
                    (1, 1) => Some(SpaceValue::One),
                    (0, 1) => Some(SpaceValue::Any),
                    _ => None,
                };
                (variable, space_value)
            })
            .collect()
    }

    /// Extract the value of each element (variable or regulation) listed under the named
    /// perturbation.
    ///
    /// Returns `None` for a candidate that `model` leaves unperturbed. Otherwise,
    /// fixed values are returned as declared and inferred values are read from `model`.
    ///
    /// # Panics
    ///
    /// The perturbation must exist in this [`ProblemEncoder`].
    pub fn decode_perturbation(
        &self,
        perturbation: &str,
        model: &Model,
    ) -> BTreeMap<PerturbedElement, Option<u32>> {
        self.problem
            .get_perturbation(perturbation)
            .unwrap_or_else(|| panic!("Unknown perturbation `{perturbation}`."))
            .keys()
            .map(|element| {
                let decoded = self.decode_perturbed_element(perturbation, *element, model);
                (*element, decoded)
            })
            .collect()
    }

    /// Extract the value of one `element` listed under the named perturbation; see
    /// [`Self::decode_perturbation`].
    ///
    /// # Panics
    ///
    /// The element must be listed under the perturbation in this [`ProblemEncoder`].
    //
    // Note: An inferred atom (or candidate selector) that no assertion references is
    //  unconstrained: it decodes to Z3's default value (`0`, or `false` = unperturbed), which
    //  in this caselies in the domain and matches the intent. See also the note on
    //  `ProblemEncoder::state_atoms`.
    pub fn decode_perturbed_element(
        &self,
        perturbation: &str,
        element: PerturbedElement,
        model: &Model,
    ) -> Option<u32> {
        let entry = self
            .problem
            .get_perturbation(perturbation)
            .and_then(|entries| entries.get(&element))
            .unwrap_or_else(|| panic!("Unknown element in perturbation `{perturbation}`."));
        if let Some(selector) = self.perturbation_selector_symbol(perturbation, element)
            && !model_eval_bool(selector, model)
        {
            // This candidate is left unperturbed, so its value is not relevant.
            return None;
        }
        Some(match entry.value {
            // An input-fixed value is returned as is.
            PerturbationValue::Fixed(value) => value,
            // An inferred value is read from the model.
            PerturbationValue::Inferred => self
                .perturbation_value_atom(perturbation, element)
                .expect("Correctness violation: Inferred value has no atom.")
                .eval_as_constant(model)
                .expect("Correctness violation: AST does not evaluate to a constant."),
        })
    }

    /// Apply the shared post-processing for decoded [`IntFunction`] values.
    /// This must be applied after all other post-processing, such as monotonicity extension.
    ///
    /// This clamps arguments to their `argument_domains`, removes the default output level,
    /// and removes duplicate and subsumed cubes (e.g., the box of a subspace specification
    /// subsumes the application points inside it). That just cleans up the function expression,
    /// without changing its semantics.
    fn finalize_int_function(function: &mut IntFunction, argument_domains: &[(u32, u32)]) {
        for (i, domain) in argument_domains.iter().enumerate() {
            function.clamp_argument(i, *domain);
        }
        function.drop_default_output_level();
        function.remove_duplicates();
        function.remove_subsumed_cubes(argument_domains);
    }

    /// Decode all requested uninterpreted update functions into [`IntFunction`] representations
    /// ([`decode_function`]). Results are already post-processed (clamping and deduplication).
    ///
    /// The function applications are extracted in one batched pass over solver assertions.
    /// All `variables` must correspond to uninterpreted update functions.
    fn decode_uninterpreted_functions(
        &self,
        variables: &[VariableId],
        solver: &Solver,
        model: &Model,
    ) -> Result<BTreeMap<VariableId, IntFunction>, anyhow::Error> {
        let functions = variables
            .iter()
            .map(|var| match self.update_function(*var) {
                UpdateFunctionDefinition::Uninterpreted(declaration) => {
                    let function = self
                        .function_data
                        .get(&declaration.name())
                        .expect("Correctness violation: Uninterpreted function must be declared.");
                    Ok((*var, function))
                }
                UpdateFunctionDefinition::FullySpecified(_) => anyhow::bail!(
                    "Variable `{}` does not have an uninterpreted function.",
                    self.problem[*var].name
                ),
            })
            .collect::<Result<Vec<_>, anyhow::Error>>()?;

        // Collect the applications of all requested functions in one pass over the assertions.
        let mut applications = functions
            .iter()
            .map(|(_, function)| (function.name().to_string(), LinkedHashSet::new()))
            .collect::<FunctionApplications>();
        for assertion in solver.enforced_constraints() {
            collect_function_applications(assertion, &mut applications);
        }

        let mut decoded = BTreeMap::new();
        for (variable, function_data) in functions {
            if decoded.contains_key(&variable) {
                continue; // `variables` can contain duplicates.
            }

            // The shared decoding (includes points, monotonicity, specifications), then the
            // final post-processing (clamping and deduplication).
            let mut int_function =
                decode_function(function_data, &applications[function_data.name()], model)?;
            Self::finalize_int_function(&mut int_function, function_data.argument_domains());
            decoded.insert(variable, int_function);
        }

        Ok(decoded)
    }

    /// Decode one update function into an [`IntFunction`]; see [`Self::decode_update_functions`].
    /// This returns a decoded [`IntFunction`] for both Boolean and multi-valued functions.
    ///
    /// Each call scans all solver assertions, so to decode multiple functions, use
    /// [`Self::decode_update_functions`] directly, which scans them only once.
    pub fn decode_update_function(
        &self,
        variable: VariableId,
        solver: &Solver,
        model: &Model,
    ) -> Result<IntFunction, anyhow::Error> {
        let function = self
            .decode_update_functions(&[variable], solver, model)?
            .remove(&variable)
            .expect("Correctness violation: Requested function must be decoded.");
        Ok(function)
    }

    /// Decode the update functions of the given `variables` into [`IntFunction`]
    /// representations. Works for both Boolean and multi-valued functions.
    ///
    /// Uninterpreted functions are reconstructed from function applications in the solver's
    /// enforced constraints, all in one pass over the assertions. Fully specified functions
    /// are converted from their existing `FnUpdate` expression. Results are post-processed
    /// (monotonicity extension, clamping and deduplication).
    pub fn decode_update_functions(
        &self,
        variables: &[VariableId],
        solver: &Solver,
        model: &Model,
    ) -> Result<BTreeMap<VariableId, IntFunction>, anyhow::Error> {
        let (uninterpreted, fully_specified): (Vec<_>, Vec<_>) = variables
            .iter()
            .partition(|var| self.update_function(**var).as_uninterpreted().is_some());

        // Decode all uninterpreted update functions from the solver assertions (includes monotonicity extension).
        let mut decoded = self.decode_uninterpreted_functions(&uninterpreted, solver, model)?;
        // Add all fully specified update functions from their existing `FnUpdate` expressions.
        for var in fully_specified {
            decoded.insert(var, self.decode_fully_specified_function(var));
        }
        Ok(decoded)
    }

    /// The update functions of all variables in a candidate network given by its decoded
    /// uninterpreted `functions` (keyed by function name, as checked by the CEGAR extension), with
    /// the fully specified ones added. Post-processed like [`Self::decode_update_functions`].
    ///
    /// This differs from [`Self::decode_update_functions`] in that it starts with already
    /// decoded IntFunctions, not from scratch (model and assertions).
    pub fn complete_update_functions(
        &self,
        functions: &BTreeMap<String, IntFunction>,
    ) -> BTreeMap<VariableId, IntFunction> {
        self.problem
            .variables()
            .map(|var| {
                let function = match self.update_function(var).as_uninterpreted() {
                    Some(declaration) => {
                        let name = declaration.name();
                        let mut function = functions[&name].clone();
                        let data = self.function_data.get(&name).expect(
                            "Correctness violation: Uninterpreted function must be declared.",
                        );
                        Self::finalize_int_function(&mut function, data.argument_domains());
                        function
                    }
                    None => self.decode_fully_specified_function(var),
                };
                (var, function)
            })
            .collect()
    }

    /// The fully specified update function of `var`, post-processed.
    fn decode_fully_specified_function(&self, var: VariableId) -> IntFunction {
        let expression = self
            .update_function(var)
            .as_fully_specified()
            .expect("Correctness violation: Function must be fully specified.");
        let mut function = self.fully_specified_int_function(var, expression);
        Self::finalize_int_function(&mut function, &self.problem.regulator_domains(var));
        function
    }

    /// Variables whose update function is uninterpreted.
    fn uninterpreted_variables(&self) -> Vec<VariableId> {
        self.problem
            .variables()
            .filter(|var| self.update_function(*var).as_uninterpreted().is_some())
            .collect()
    }

    /// Wrap the known `expression` of a fully specified update function as an [`IntFunction`]
    /// (without the final post-processing).
    fn fully_specified_int_function(
        &self,
        variable: VariableId,
        expression: &FnUpdate,
    ) -> IntFunction {
        let arg_signatures = self.problem[variable]
            .regulators_iter()
            .map(|var| (var, self.problem[var].ast_type()))
            .collect::<Vec<_>>();
        IntFunction::from_update_function(expression, &arg_signatures)
    }

    /// Decode the full Boolean network represented by this inference problem and model.
    /// If the model is not fully Boolean, returns an error.
    ///
    /// Uninterpreted update functions are decoded in a batch. Fully specified update functions
    /// are copied directly without converting through [`IntFunction`].
    pub fn decode_boolean_network(
        &self,
        solver: &Solver,
        model: &Model,
        infer_graph: bool,
    ) -> Result<BooleanNetwork, anyhow::Error> {
        let mut names = Vec::new();
        for var in self.problem.variables() {
            names.push(self.problem[var].name.clone());
        }

        let mut rg = RegulatoryGraph::new(names);
        for var in self.problem.variables() {
            let var_data = &self.problem[var];
            for reg in var_data.regulators.iter() {
                // Don't include essential/monotonic constraints,
                // we'll infer the graph automatically.
                rg.add_raw_regulation(Regulation {
                    regulator: *reg,
                    target: var,
                    observable: false,
                    monotonicity: None,
                })
                .map_err(|e| anyhow!(e))?;
            }
        }

        // Decode all uninterpreted update functions from the model.
        // Decoding them all at once allows to do a single pass over the solver assertions.
        let decoded_uninterpreted =
            self.decode_uninterpreted_functions(&self.uninterpreted_variables(), solver, model)?;

        let mut bn = BooleanNetwork::new(rg);
        for var in self.problem.variables() {
            let var_data = &self.problem[var];
            let function = match self.update_function(var) {
                UpdateFunctionDefinition::Uninterpreted(_) => {
                    let function = decoded_uninterpreted
                        .get(&var)
                        .expect("Uninterpreted function must exist in the batch result.");
                    let regulators = Vec::from_iter(var_data.regulators.iter().cloned());
                    function.as_update_function(&regulators)?
                }
                // Directly copy the fully specified update function from the expression,
                // so that it does not change from its original form.
                UpdateFunctionDefinition::FullySpecified(expression) => expression.clone(),
            };
            bn.set_update_function(var, Some(function))
                .map_err(|e| anyhow!(e))?;
        }

        if infer_graph {
            bn = bn.infer_valid_graph().map_err(|e| anyhow!(e))?;
        }
        Ok(bn)
    }
}
