use super::{Encoder, ProblemEncoder};
use crate::bn_inference::{PerturbationValue, PerturbedElement, UpdateFunctionDefinition};
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::monotonicity::{
    MonotonicityExtension, monotonicity_extension_from_solver,
};
use crate::smt_solver::utils::{IntFunction, extract_function_points};

use anyhow::anyhow;
use biodivine_lib_param_bn::{BooleanNetwork, Regulation, RegulatoryGraph, VariableId};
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

    /// Extract the update function inferred for the given [`VariableId`].
    ///
    /// Uninterpreted functions are reconstructed from applications that appear in the solver's
    /// enforced constraints, evaluated in `model`. Registered monotonicity then relaxes those
    /// exact input points into inequalities. Fully specified functions are translated from their
    /// explicit expression instead.
    ///
    /// Afterwards, each argument is clamped to its problem domain (dropping atoms that are
    /// always true on that interval), the default output level is removed, and duplicate
    /// clauses are cleaned up.
    pub fn decode_update_function(
        &self,
        variable: VariableId,
        solver: &Solver,
        model: &Model,
    ) -> Result<IntFunction, anyhow::Error> {
        let mut function = match self.update_function(variable) {
            UpdateFunctionDefinition::Uninterpreted(declaration) => {
                // Collect input/output points from every application of this function that
                // appears in a constraint the current strategy actually enforces.
                //
                // TODO: A syntactic occurrence is not always a point this `model` depends on.
                //       Dead `ite` branches of candidate perturbations, unused state/perturbation
                //       atoms, unsatisfied soft constraints, and extension lemmas/bounds can mention
                //       `f` without pinning it, so decode can print an arbitrary completion.
                //       Substituting the candidate selectors and simplifying would help for
                //       explicit `ite`s, but is not a general relevance test. See also the TODO on
                //       `ProblemEncoder::state_atoms`.
                let mut point_function =
                    extract_function_points(solver.enforced_constraints(), declaration, model)?;
                // The extracted points are equalities. If an argument is monotone, rewrite
                // `x = v` as `x >= v` (positive) or `x <= v` (negative).
                if let Some(fn_mono) = monotonicity_extension(solver).and_then(|ext| {
                    ext.monotonicity_registry()
                        .function_monotonicity(&declaration.name())
                }) {
                    for (i, polarity) in fn_mono.monotone_arguments() {
                        point_function.relax_monotone_argument(*i, *polarity);
                    }
                }
                point_function
            }
            UpdateFunctionDefinition::FullySpecified(expression) => {
                // The expression is already known; just wrap it as an `IntFunction`.
                let var_data = &self.problem[variable];
                let arg_signatures = var_data
                    .regulators_iter()
                    .map(|var| (var, self.problem[var].ast_type()))
                    .collect::<Vec<_>>();
                IntFunction::from_update_function(expression, &arg_signatures)
            }
        };

        // Drop atoms that are universally true on each regulator's declared domain (e.g. `x >= 0` when the domain is `[0, 1]`).
        for (i, reg) in self.problem[variable].regulators.iter().enumerate() {
            function.clamp_argument(i, self.problem[*reg].domain);
        }
        function.drop_default_output_level(); // Output `0` is the implicit default of an `IntFunction`.
        function.remove_duplicates();
        Ok(function)
    }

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

        let mut bn = BooleanNetwork::new(rg);
        for var in self.problem.variables() {
            let var_data = &self.problem[var];
            let function = self.decode_update_function(var, solver, model)?;
            let regulators = Vec::from_iter(var_data.regulators.iter().cloned());
            let function = function.as_update_function(&regulators)?;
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
