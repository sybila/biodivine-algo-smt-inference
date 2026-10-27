use super::{Encoder, WildTypeEncoder};
use crate::bn_inference::{PerturbationValue, UpdateFunctionDefinition};
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::monotonicity::{
    MonotonicityExtension, monotonicity_extension_from_solver,
};
use crate::smt_solver::utils::{IntFunction, extract_function_points};

use anyhow::anyhow;
use biodivine_lib_param_bn::{BooleanNetwork, Regulation, RegulatoryGraph, VariableId};
use std::collections::BTreeMap;
use z3::Model;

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

impl WildTypeEncoder {
    /// Extract the valuation of variables in the given state according to the provided Z3 model.
    ///
    /// # Panics
    ///
    /// The state must exist in this [`WildTypeEncoder`].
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

    /// Extract the value of each variable listed under the named perturbation.
    ///
    /// Fixed values are returned as declared. Inferred values are read from `model`.
    ///
    /// # Panics
    ///
    /// The perturbation must exist in this [`WildTypeEncoder`].
    pub fn decode_perturbation(
        &self,
        perturbation: &str,
        model: &Model,
    ) -> BTreeMap<VariableId, u32> {
        let entries = self
            .problem
            .get_perturbation(perturbation)
            .unwrap_or_else(|| panic!("Unknown perturbation `{perturbation}`."));
        entries
            .iter()
            .map(|(var, value)| {
                let decoded = match *value {
                    PerturbationValue::Fixed(value) => value,
                    PerturbationValue::Inferred => self
                        .perturbation_value_symbol(perturbation, *var)
                        .expect("Correctness violation: Inferred value has no symbol.")
                        .eval_as_constant(model)
                        .expect("Correctness violation: AST does not evaluate to a constant."),
                };
                (*var, decoded)
            })
            .collect()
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
