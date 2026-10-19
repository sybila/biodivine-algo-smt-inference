use crate::bn_inference::InferenceProblem;
use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::constraints::{
    RegulatorIsEssential, RegulatorIsMonotone, SoftConstraint, ValueComparison,
};
use crate::smt_solver::DynSolverExtension;
use crate::smt_solver::extensions::bounded_int::BoundedIntExtension;
use crate::smt_solver::extensions::monotonicity::{
    DynMonotonicityExtension, InstantiatedEagerMonotonicity, InstantiatedLazyMonotonicity,
    MonotonicityExtension, QuantifiedAggregatedMonotonicity, QuantifiedIndividualMonotonicity,
};
use crate::smt_solver::utils::{IntFunction, MapDynAst, TypedAst, extract_function_points};
use crate::smt_solver::{SoftConstraintStrategy, Solver};
use anyhow::{anyhow, bail};
use biodivine_lib_param_bn::{BooleanNetwork, Regulation, RegulatoryGraph, VariableId};
use log::info;
use std::collections::{BTreeMap, HashMap, HashSet};
use z3::ast::{Bool, Int};
use z3::{AstKind, Model};

/// A static collection of SMT formulas and declarations that are collectively used to
/// actually encode an [`InferenceProblem`] into a solver query. Subsequently, this object
/// is also used to translate the elements of the resulting model back into an interpretable
/// result.
pub struct InferenceProblemEncoder {
    /// Referencing the associated inference problem.
    pub problem: InferenceProblem,
    /// Update function definitions of model variables.
    update_functions: BTreeMap<VariableId, UpdateFunctionDefinition>,
    /// Assigns each declared state the literals necessary to construct the state.
    state_atoms: BTreeMap<String, BTreeMap<VariableId, TypedAst>>,
}

impl InferenceProblemEncoder {
    /// Build declarations and state atoms, configure extensions, then construct a [`Solver`]
    /// and assert all constraints.
    ///
    /// If `propagate_observations` is set to `true`, the encoder will try to inline known
    /// values of atoms that are fully determined by observations.
    ///
    /// Under [`SoftConstraintStrategy::FORBIDDEN`], encoding fails if the problem contains any
    /// [`SoftConstraint`]. The check runs after [`Self::prepare`] and before [`Solver::new`],
    /// so a forbidden soft problem does not produce a half-built solver.
    ///
    /// TODO: `monotonicity` is an encode argument for now; later this should only get a strategy enum
    /// and create the appropriate monotonicity extension internally.
    pub fn encode(
        problem: InferenceProblem,
        propagate_observations: bool,
        strategy: SoftConstraintStrategy,
        monotonicity: DynMonotonicityExtension,
    ) -> Result<(Self, Solver), anyhow::Error> {
        let (encoder, extensions) = Self::prepare(problem, propagate_observations, monotonicity)?;
        if strategy == SoftConstraintStrategy::FORBIDDEN
            && encoder
                .problem
                .constraints()
                .any(|c| c.downcast_ref::<SoftConstraint>().is_some())
        {
            bail!("SoftConstraintStrategy::FORBIDDEN rejects problems that contain SoftConstraint");
        }
        let mut solver = Solver::new(strategy, extensions)?;
        encoder.assert_into(&mut solver)?;
        Ok((encoder, solver))
    }

    /// Create function declarations and state atoms, then configure the bounded-int and
    /// monotonicity extensions. Does not construct a [`Solver`].
    ///
    /// If `propagate_observations` is set to `true`, the encoder will try to inline known
    /// values of atoms that are fully determined by observations.
    pub fn prepare(
        problem: InferenceProblem,
        propagate_observations: bool,
        mut monotonicity: DynMonotonicityExtension,
    ) -> Result<(Self, Vec<DynSolverExtension>), anyhow::Error> {
        let mut encoder = InferenceProblemEncoder {
            update_functions: problem
                .variables()
                .map(|var| {
                    let def = UpdateFunctionDefinition::from_variable_data(&problem, var);
                    (var, def)
                })
                .collect(),
            state_atoms: problem
                .states()
                .map(|state| {
                    let atoms = Self::mk_state_atoms(&problem, state.as_str());
                    (state, atoms)
                })
                .collect(),
            problem,
        };

        if propagate_observations {
            // For each state, find observations that reason about this state. In these observations,
            // detect exact observations and use those to replace current free atoms with known
            // state values.
            for constraint in encoder.problem.constraints() {
                let Some(constraint) = constraint.downcast_ref::<ValueComparison>() else {
                    continue;
                };
                let Some((state, var, value)) = constraint.as_assignment() else {
                    continue;
                };

                let atoms = encoder
                    .state_atoms
                    .get_mut(&state)
                    .expect("Unreachable: State must exist.");
                let val_const = encoder.problem[var].ast_type().new_value(value);
                atoms.insert(var, val_const);
                info!("Propagated value of `{var:?}` in state `{state}` to `{value}.");
            }
        }

        let mut bounded_int_ext = BoundedIntExtension::new_strict();

        // Declare domains for `Int` update functions as long as they are uninterpreted:
        for (var, func) in &encoder.update_functions {
            let var_data = &encoder.problem[*var];
            if var_data.is_int()
                && let Some(declaration) = func.as_uninterpreted()
            {
                bounded_int_ext.declare_int(declaration, Some(var_data.domain))?;
            }
        }

        // Declare domains for known `Int` atoms:
        for atoms in encoder.state_atoms.values() {
            for (var, atom) in atoms {
                let var_data = &encoder.problem[*var];
                if var_data.is_int() {
                    if atom.as_dyn_ref().kind() == AstKind::Numeral {
                        // If observation propagation is enabled, some of these atoms could
                        // be constants, in which case we don't want to assert their bounds.
                        continue;
                    }

                    let func = atom.as_dyn_ref().decl();
                    bounded_int_ext.declare_int(&func, Some(var_data.domain))?;
                }
            }
        }

        for constraint in encoder.problem.constraints() {
            constraint.validate(&encoder.problem)?;

            // TODO: New constraint types that need pre-registration must be added here.
            if let Some(c) = constraint.downcast_ref::<RegulatorIsMonotone>() {
                // Monotonicity has to be registered (only `RegulatorIsMonotone` needs this).
                c.register_monotonicity(&encoder, monotonicity.as_mut())?;
            }
            if let Some(c) = constraint.downcast_ref::<RegulatorIsEssential>() {
                // Auxiliary ints (introduced by essentiality encoding) have to be declared
                // TODO: At the moment, `RegulatorIsEssential` is the only constraint whose encoding can generate
                //       additional Int declarations. If more constraints need introducing new constants/variables,
                //       we should consider adding an option to the encoder to allow for encoder-owned auxiliary atoms.
                c.declare_auxiliary_ints(&encoder, &mut bounded_int_ext)?;
            }
        }

        Ok((encoder, vec![Box::new(bounded_int_ext), monotonicity]))
    }

    /// Assert every constraint into an already constructed [`Solver`].
    pub fn assert_into(&self, solver: &mut Solver) -> Result<(), anyhow::Error> {
        for constraint in self.problem.constraints() {
            constraint.assert_self(self, solver)?;
        }
        Ok(())
    }

    /// First registered monotonicity extension, if any.
    ///
    /// `dyn SolverExtension` cannot be downcast to `dyn MonotonicityExtension`, so each
    /// concrete type is tried in turn.
    fn monotonicity_extension(solver: &Solver) -> Option<&dyn MonotonicityExtension> {
        for ext in solver.extensions() {
            if let Some(e) = ext.downcast_ref::<InstantiatedEagerMonotonicity>() {
                return Some(e);
            }
            if let Some(e) = ext.downcast_ref::<InstantiatedLazyMonotonicity>() {
                return Some(e);
            }
            if let Some(e) = ext.downcast_ref::<QuantifiedIndividualMonotonicity>() {
                return Some(e);
            }
            if let Some(e) = ext.downcast_ref::<QuantifiedAggregatedMonotonicity>() {
                return Some(e);
            }
        }
        None
    }

    /// A static helper which creates one free atom for each variable value in a specific state.
    ///
    /// Note that the naming is deterministic, i.e., calling this method multiple times
    /// with the same `problem` and `variable` produces the same set of atoms.
    fn mk_state_atoms(problem: &InferenceProblem, state: &str) -> BTreeMap<VariableId, TypedAst> {
        problem
            .variables()
            .map(|var| {
                let name = format!("state_{}_{}", state, var.to_index());
                (var, problem[var].new_const(name.as_str()))
            })
            .collect()
    }

    /// Retrieve the update function definition of the given variable.
    ///
    /// # Panics
    ///
    /// Fails if the variable is not valid in this [`InferenceProblemEncoder`].
    pub fn update_function(&self, variable: VariableId) -> &UpdateFunctionDefinition {
        self.update_functions
            .get(&variable)
            .unwrap_or_else(|| panic!("Variable `{variable:?}` not found."))
    }

    /// Retrieve a set of names of all fn declaration that are valid uninterpreted update
    /// functions.
    ///
    /// This is useful since all defined SMT constants are by design uninterpreted functions,
    /// and we need to distinguish them from actual update functions sometimes.
    pub fn valid_update_fn_names(&self) -> HashSet<String> {
        self.update_functions
            .values()
            .filter_map(|func| func.as_uninterpreted())
            .map(|func| func.name())
            .collect()
    }

    /// Retrieve the atom encoding the value of a particular variable in the given `state`.
    pub fn state_atom(&self, state: &str, variable: VariableId) -> &TypedAst {
        let atoms = self
            .state_atoms
            .get(state)
            .unwrap_or_else(|| panic!("Unknown state `{state}`."));
        atoms
            .get(&variable)
            .unwrap_or_else(|| panic!("Unknown variable `{variable:?}`."))
    }

    /// Create a function application that calls the update function of the given variable
    /// on the provided arguments. The result can be either a function application if the
    /// function is uninterpreted, or an explicit expression if the function is fully defined.
    ///
    /// # Panics
    ///
    /// If the number of arguments or argument types do not match what is expected for
    /// the update function, or if the given variable does not exist at all.
    pub fn mk_update_function_call(&self, variable: VariableId, args: &[TypedAst]) -> TypedAst {
        let function = self.update_function(variable);

        // Check that the type is correct.
        let variable = &self.problem[variable];
        assert_eq!(
            variable.regulators.len(),
            args.len(),
            "Expected {} arguments, but got {}.",
            args.len(),
            variable.regulators.len()
        );
        for (arg, var) in args.iter().zip(variable.regulators.iter()) {
            assert_eq!(
                arg.sort_kind(),
                self.problem[*var].sort_kind(),
                "Expected variable {var:?} to have type `{:?}`.",
                arg.sort_kind()
            );
        }

        // Make the function call and wrap it into `TypedAst`.
        match function {
            UpdateFunctionDefinition::Uninterpreted(declaration) => TypedAst::cast_dynamic(
                variable.ast_type(),
                declaration.apply(&args.iter().dyn_vec()),
            ),
            UpdateFunctionDefinition::FullySpecified(expression) => {
                let substitutions = Iterator::zip(variable.regulators.iter(), args.iter())
                    .map(|(var, ast)| {
                        let ast: Bool = match ast {
                            // For `Int` variables, require them to be non-zero:
                            TypedAst::Int(value) => value.ge(Int::from_u64(1)),
                            // For `Bool` variables, just use them directly:
                            TypedAst::Bool(value) => value.clone(),
                        };
                        (*var, ast)
                    })
                    .collect::<HashMap<_, _>>();
                TypedAst::from_fn_update(expression, &substitutions)
            }
        }
    }

    /// Extract the valuation of variables in the given state according to the provided Z3 model.
    ///
    /// # Panics
    ///
    /// The state must exist in this [`InferenceProblemEncoder`].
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
                // `x = v` as `x >= v` (positive) or `x <= v` (negative)
                if let Some(fn_mono) = Self::monotonicity_extension(solver).and_then(|ext| {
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
