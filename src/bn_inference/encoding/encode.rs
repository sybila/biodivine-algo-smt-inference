use super::InferenceProblemEncoder;
use crate::bn_inference::InferenceProblem;
use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::constraints::{
    RegulatorIsEssential, RegulatorIsMonotone, SoftConstraint, ValueComparison,
};
use crate::smt_solver::DynSolverExtension;
use crate::smt_solver::extensions::bounded_int::BoundedIntExtension;
use crate::smt_solver::extensions::monotonicity::{
    MonotonicityEncoding, build_monotonicity_extension,
};
use crate::smt_solver::utils::{MapDynAst, TypedAst};
use crate::smt_solver::{SoftConstraintStrategy, Solver};

use anyhow::bail;
use biodivine_lib_param_bn::VariableId;
use log::info;
use std::collections::{BTreeMap, HashMap, HashSet};
use z3::AstKind;
use z3::ast::{Bool, Int};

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
    /// `optimize_boolean_quantifiers` is forwarded to [`build_monotonicity_extension`] and is
    /// only used by [`MonotonicityEncoding::QuantifiedIndividual`].
    pub fn encode(
        problem: InferenceProblem,
        propagate_observations: bool,
        strategy: SoftConstraintStrategy,
        monotonicity: MonotonicityEncoding,
        optimize_boolean_quantifiers: bool,
    ) -> Result<(Self, Solver), anyhow::Error> {
        let (encoder, extensions) = Self::prepare(
            problem,
            propagate_observations,
            monotonicity,
            optimize_boolean_quantifiers,
        )?;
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
    ///
    /// The monotonicity extension is built from `monotonicity` via [`build_monotonicity_extension`].
    pub fn prepare(
        problem: InferenceProblem,
        propagate_observations: bool,
        monotonicity: MonotonicityEncoding,
        optimize_boolean_quantifiers: bool,
    ) -> Result<(Self, Vec<DynSolverExtension>), anyhow::Error> {
        let mut monotonicity =
            build_monotonicity_extension(monotonicity, optimize_boolean_quantifiers);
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

            // TODO: Fully specified monotonicity/essentiality is for now handled via a sidecar Z3
            // query (`check_fully_specified`). This may later be handled by a dedicated solver
            // extension for fully specified update functions, instead of living in `prepare`.

            // TODO: New constraint types that need pre-registration must be added here.
            if let Some(c) = constraint.downcast_ref::<RegulatorIsMonotone>() {
                if encoder
                    .update_function(c.target())
                    .as_fully_specified()
                    .is_some()
                {
                    c.check_fully_specified(&encoder)?;
                } else {
                    // Monotonicity of uninterpreted functions has to be registered
                    // (only `RegulatorIsMonotone` needs this).
                    c.register_monotonicity(&encoder, monotonicity.as_mut())?;
                }
            }
            if let Some(c) = constraint.downcast_ref::<RegulatorIsEssential>() {
                if encoder
                    .update_function(c.target())
                    .as_fully_specified()
                    .is_some()
                {
                    c.check_fully_specified(&encoder)?;
                } else {
                    // Auxiliary ints (introduced by essentiality encoding) have to be declared.
                    // TODO: At the moment, `RegulatorIsEssential` is the only constraint whose encoding can generate
                    //       additional Int declarations. If more constraints need introducing new constants/variables,
                    //       we should consider adding an option to the encoder to allow for encoder-owned auxiliary atoms.
                    c.declare_auxiliary_ints(&encoder, &mut bounded_int_ext)?;
                }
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
    /// Fully specified updates have no SMT `FuncDecl` and are not included. This is useful
    /// since all defined SMT constants are by design uninterpreted functions, and we need
    /// to distinguish them from actual update functions sometimes.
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
}
