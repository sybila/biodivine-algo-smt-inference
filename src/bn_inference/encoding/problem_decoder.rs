use super::{Encoder, ProblemEncoder};
use crate::bn_inference::{PerturbationValue, PerturbedElement, UpdateFunctionDefinition};
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::monotonicity::{
    MonotonicityExtension, monotonicity_extension_from_solver,
};
use crate::smt_solver::utils::{IntFunction, extract_function_points_batch};

use anyhow::anyhow;
use biodivine_lib_param_bn::{BooleanNetwork, FnUpdate, Regulation, RegulatoryGraph, VariableId};
use std::collections::BTreeMap;
use z3::Model;
use z3::ast::Bool;

/// First registered monotonicity extension of the given [`Solver`], if any.
///
/// `dyn SolverExtension` cannot be downcast to `dyn MonotonicityExtension`, so
/// [`monotonicity_extension_from_solver`] tries each concrete type.
fn monotonicity_extension(solver: &Solver) -> Option<&dyn MonotonicityExtension> {
    solver
        .extensions()
        .iter()
        .find_map(|ext| monotonicity_extension_from_solver(ext.as_ref()))
}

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
    // TODO: An inferred atom (or candidate selector) that no asserted constraint references
    //  is unconstrained: it decodes to an arbitrary value, which can lie outside the domain
    //  because no `Int` bounds are asserted for it, and projecting onto it multiplies the
    //  enumerated solutions. To be resolved with the decoding and enumeration rework; see
    //  also the TODO on `ProblemEncoder::state_atoms`.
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
            && !eval_bool(selector, model)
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
    /// This clamps arguments to their variable domains, removes the default output level,
    /// and deduplicates clauses.
    fn finalize_int_function(&self, variable: VariableId, function: &mut IntFunction) {
        for (i, reg) in self.problem[variable].regulators.iter().enumerate() {
            function.clamp_argument(i, self.problem[*reg].domain);
        }
        function.drop_default_output_level();
        function.remove_duplicates();
    }

    /// Decode all requested uninterpreted update functions into [`IntFunction`] representations.
    /// Results are already post-processed, including monotonicity extension and clamping.
    ///
    /// The function applications are extracted in one batched pass over solver assertions.
    /// All `variables` must correspond to uninterpreted update functions.
    fn decode_uninterpreted_functions(
        &self,
        variables: &[VariableId],
        solver: &Solver,
        model: &Model,
    ) -> Result<BTreeMap<VariableId, IntFunction>, anyhow::Error> {
        let declarations = variables
            .iter()
            .map(|var| match self.update_function(*var) {
                UpdateFunctionDefinition::Uninterpreted(declaration) => Ok((*var, declaration)),
                UpdateFunctionDefinition::FullySpecified(_) => anyhow::bail!(
                    "Variable `{}` does not have an uninterpreted function.",
                    self.problem[*var].name
                ),
            })
            .collect::<Result<Vec<_>, anyhow::Error>>()?;
        let declaration_refs = declarations
            .iter()
            .map(|(_, declaration)| *declaration)
            .collect::<Vec<_>>();

        // Extract plain function points from the solver assertions for all uninterpreted functions.
        let mut decoded_uninterpreted =
            extract_function_points_batch(solver.enforced_constraints(), &declaration_refs, model)?;

        let monotonicity = monotonicity_extension(solver);
        let mut decoded = BTreeMap::new();
        for (variable, declaration) in declarations {
            if decoded.contains_key(&variable) {
                continue; // `variables` can contain duplicates.
            }
            let mut point_function = decoded_uninterpreted
                .remove(&declaration.name())
                .expect("Correctness violation: Requested function must be extracted.");
            // Extend the function points with monotonicity information.
            extend_point_function_with_monotonicity(
                &mut point_function,
                &declaration.name(),
                monotonicity,
            );
            // Apply final post-processing (clamping and deduplication).
            self.finalize_int_function(variable, &mut point_function);
            decoded.insert(variable, point_function);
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
            let expression = self
                .update_function(var)
                .as_fully_specified()
                .expect("Correctness violation: Function must be fully specified.");
            let mut function = self.fully_specified_int_function(var, expression);
            self.finalize_int_function(var, &mut function);
            decoded.insert(var, function);
        }
        Ok(decoded)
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

/// Value of `formula` in `model`, with model completion.
fn eval_bool(formula: &Bool, model: &Model) -> bool {
    model
        .eval(formula, true)
        .and_then(|it| it.as_bool())
        .expect("Correctness violation: Formula does not evaluate to a Boolean.")
}

/// Extend the given function points according to the monotonicity.
fn extend_point_function_with_monotonicity(
    point_function: &mut IntFunction,
    fn_name: &str,
    monotonicity: Option<&dyn MonotonicityExtension>,
) {
    // The extracted points are equalities. If an argument is monotone, rewrite
    // `x = v` as `x >= v` (positive) or `x <= v` (negative).
    if let Some(fn_mono) =
        monotonicity.and_then(|ext| ext.monotonicity_registry().function_monotonicity(fn_name))
    {
        for (i, polarity) in fn_mono.monotone_arguments() {
            point_function.relax_monotone_argument(*i, *polarity);
        }
    }
}
