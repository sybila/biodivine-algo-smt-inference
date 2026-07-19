use crate::bn_inference::InferenceProblem;
use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::constraints::{SpaceBinding, SpaceVariableBinding, ValueComparison};
use crate::smt_solver::typed_ast::{MapDynAst, TypedAst};
use crate::smt_solver::{
    AbstractBoundedIntSolver, AbstractMonotoneSolver, AbstractSolver, IntFunction,
};
use anyhow::anyhow;
use biodivine_lib_param_bn::{BooleanNetwork, Regulation, RegulatoryGraph, VariableId};
use log::info;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::{c_uint, c_void};
use z3::ast::{Ast, Bool, Int};
use z3::{AstKind, Model};
use z3_sys::{Z3_context, Z3_solver_callback};

/// A static collection of SMT formulas and declarations that are collectively used to
/// actually encode an [`InferenceProblem`] into a solver query. Subsequently, this object
/// is also used to translate the elements of the resulting model back into an interpretable
/// result.
pub struct InferenceProblemEncoder<SOLVER> {
    /// Referencing the associated inference problem.
    pub problem: InferenceProblem<SOLVER>,
    /// Update function definitions of model variables.
    update_functions: BTreeMap<VariableId, UpdateFunctionDefinition>,
    /// Assigns each declared state the literals necessary to construct the state.
    state_atoms: BTreeMap<String, BTreeMap<VariableId, TypedAst>>,
}

fn propagate_space_variable_bindings<SOLVER: AbstractSolver + 'static>(
    problem: &InferenceProblem<SOLVER>,
    state_atoms: &mut BTreeMap<String, BTreeMap<VariableId, TypedAst>>,
    space_name: &str,
    variable_binding: &SpaceVariableBinding,
) {
    let (low_value, high_value) = variable_binding.propagated_bounds();
    if low_value.is_none() && high_value.is_none() {
        return;
    }

    let space = problem
        .get_space(space_name)
        .expect("Unreachable: Space must exist.");
    let variable = variable_binding.variable();
    let ast_type = problem[variable].ast_type();

    if let Some(value) = low_value {
        let atoms = state_atoms
            .get_mut(space.low())
            .expect("Unreachable: Space low state must exist.");
        atoms.insert(variable, ast_type.new_value(value));
        info!(
            "Propagated low bound of `{variable:?}` in space `{}` to `{value}`.",
            space.name()
        );
    }

    if let Some(value) = high_value {
        let atoms = state_atoms
            .get_mut(space.high())
            .expect("Unreachable: Space high state must exist.");
        atoms.insert(variable, ast_type.new_value(value));
        info!(
            "Propagated high bound of `{variable:?}` in space `{}` to `{value}`.",
            space.name()
        );
    }
}

impl<SOLVER: AbstractBoundedIntSolver + 'static> InferenceProblemEncoder<SOLVER> {
    /// Build a new encoder for a given [`InferenceProblem`] while also adding all
    /// required assertions to the given solver.
    ///
    /// Once created, the encoder (and the underlying problem) should effectively remain immutable
    /// to guarantee that the problem and its encoding stay in sync.
    ///
    /// If `propagate_observations` is set to `true`, the encoder will try to inline known
    /// values of atoms that are fully determined by observations.
    pub fn new(
        problem: InferenceProblem<SOLVER>,
        solver: &mut SOLVER,
        propagate_observations: bool,
    ) -> Result<Self, anyhow::Error> {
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
            //
            // For each space, find variable bindings and inline low/high bound atoms when fully
            // determined by the allowed literals.
            for constraint in encoder.problem.constraints() {
                if let Some(constraint) = constraint.downcast_ref::<ValueComparison>() {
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

                if let Some(constraint) = constraint.downcast_ref::<SpaceBinding>() {
                    for variable_binding in constraint.variable_bindings() {
                        propagate_space_variable_bindings(
                            &encoder.problem,
                            &mut encoder.state_atoms,
                            constraint.space(),
                            variable_binding,
                        );
                    }
                }

                if let Some(constraint) = constraint.downcast_ref::<SpaceVariableBinding>() {
                    propagate_space_variable_bindings(
                        &encoder.problem,
                        &mut encoder.state_atoms,
                        constraint.space(),
                        constraint,
                    );
                }
            }
        }

        // Build a bias map that says each subspace that is not fully fixed should
        // primarily default to a `*` value.
        let mut variable_bias = BTreeMap::new();
        for space_name in encoder.problem.spaces() {
            // TODO: For now, this only works with Boolean variables
            let space = encoder.problem.get_space(&space_name).unwrap();
            let low_state = &encoder.state_atoms[space.low()];
            let high_state = &encoder.state_atoms[space.high()];
            for val in low_state.values() {
                if let Some(val) = val.as_bool()
                    && val.as_bool().is_none()
                {
                    // `val` is Boolean, and it is not a constant
                    variable_bias.insert(val.get_z3_ast(), false);
                }
            }
            for val in high_state.values() {
                if let Some(val) = val.as_bool()
                    && val.as_bool().is_none()
                {
                    variable_bias.insert(val.get_z3_ast(), true);
                }
            }
        }

        let propagator = Box::new(BiasPropagator {
            ctx: solver.z3_ctx().clone(),
            bias_map: variable_bias.clone(),
        });

        unsafe {
            info!(
                "Building user propagator with {} biases.",
                variable_bias.len()
            );

            // Convert the context into a raw pointer so we can hand it to Z3
            // without Rust dropping it prematurely.
            let user_context = Box::into_raw(propagator) as *mut c_void;

            let ctx = solver.z3_ctx().get_z3_context();
            let solver = solver.z3_solver().get_z3_solver();

            // Initialize User Propagator
            z3_sys::Z3_solver_propagate_init(
                ctx,
                solver,
                user_context,
                Some(push_cb),
                Some(pop_cb),
                Some(fresh_cb),
            );

            let val_false = z3_sys::Z3_mk_false(ctx).unwrap();
            let val_true = z3_sys::Z3_mk_true(ctx).unwrap();

            for (var, val) in &variable_bias {
                z3_sys::Z3_solver_set_initial_value(
                    ctx,
                    solver,
                    *var,
                    if *val { val_true } else { val_false },
                );
                z3_sys::Z3_solver_propagate_register(ctx, solver, *var);
            }

            // Register the `decide` callback itself
            z3_sys::Z3_solver_propagate_decide(ctx, solver, Some(decide_cb));
        }

        // Declare domains for `Int` update functions as long as they are uninterpreted:
        for (var, func) in &encoder.update_functions {
            let var_data = &encoder.problem[*var];
            if var_data.is_int()
                && let Some(declaration) = func.as_uninterpreted()
            {
                solver.declare_int(declaration, Some(var_data.domain))?;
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
                    solver.declare_int(&func, Some(var_data.domain))?;
                }
            }
        }

        for constraint in encoder.problem.constraints() {
            constraint.assert_self(&encoder, solver)?;
        }

        Ok(encoder)
    }
}

impl<SOLVER: AbstractSolver + 'static> InferenceProblemEncoder<SOLVER> {
    /// A static helper which creates one free atom for each variable value in a specific state.
    ///
    /// Note that the naming is deterministic, i.e., calling this method multiple times
    /// with the same `problem` and `variable` produces the same set of atoms.
    fn mk_state_atoms(
        problem: &InferenceProblem<SOLVER>,
        state: &str,
    ) -> BTreeMap<VariableId, TypedAst> {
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
}

impl<SOLVER: AbstractMonotoneSolver + 'static> InferenceProblemEncoder<SOLVER> {
    /// Apply the shared post-processing for decoded [`IntFunction`] values.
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

    /// Decode all requested uninterpreted update functions into [`IntFunction`] values.
    ///
    /// The function applications are extracted in one batched pass over solver assertions.
    /// All `variables` must correspond to uninterpreted update functions.
    pub fn decode_uninterpreted_functions(
        &self,
        variables: &[VariableId],
        solver: &SOLVER,
        model: &Model,
    ) -> Result<BTreeMap<VariableId, IntFunction>, anyhow::Error> {
        let declarations = variables
            .iter()
            .map(|var| match self.update_function(*var) {
                UpdateFunctionDefinition::Uninterpreted(declaration) => Ok((*var, declaration)),
                UpdateFunctionDefinition::FullySpecified(_) => {
                    anyhow::bail!("Variable `{var:?}` does not have an uninterpreted function.")
                }
            })
            .collect::<Result<Vec<_>, anyhow::Error>>()?;
        let declaration_refs = declarations
            .iter()
            .map(|(_, declaration)| *declaration)
            .collect::<Vec<_>>();
        let decoded_uninterpreted =
            solver.extract_combined_monotone_fn_points_batch(&declaration_refs, model)?;

        let mut decoded = BTreeMap::new();
        for (variable, declaration) in declarations {
            let mut function = decoded_uninterpreted
                .get(&declaration.name())
                .cloned()
                .expect("Uninterpreted function must exist in the batch result.");
            self.finalize_int_function(variable, &mut function);
            decoded.insert(variable, function);
        }

        Ok(decoded)
    }

    /// Decode one update function into an [`IntFunction`].
    ///
    /// Uninterpreted functions are extracted from the solver/model. Fully specified functions
    /// are converted from their existing [`FnUpdate`] expression.
    ///
    /// TODO: Using this method in a loop over all variables is significantly slower than decoding
    ///       all functions in a single batch. This single-pass is already implemented in [Self::decode_uninterpreted_functions]
    ///       and something similar should be used instead of this method whenever possible.
    pub fn decode_update_function(
        &self,
        variable: VariableId,
        solver: &SOLVER,
        model: &Model,
    ) -> Result<IntFunction, anyhow::Error> {
        let mut function = match self.update_function(variable) {
            UpdateFunctionDefinition::Uninterpreted(declaration) => {
                solver.extract_combined_monotone_fn_points(declaration, model)?
            }
            UpdateFunctionDefinition::FullySpecified(expression) => {
                let var_data = &self.problem[variable];
                let arg_signatures = var_data
                    .regulators_iter()
                    .map(|var| (var, self.problem[var].ast_type()))
                    .collect::<Vec<_>>();
                IntFunction::from_update_function(expression, &arg_signatures)
            }
        };
        self.finalize_int_function(variable, &mut function);
        Ok(function)
    }

    /// Decode the full Boolean network represented by this inference problem and model.
    ///
    /// Uninterpreted update functions are decoded in a batch. Fully specified update functions
    /// are copied directly without converting through [`IntFunction`].
    pub fn decode_boolean_network(
        &self,
        solver: &SOLVER,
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

        // Decode all uninterpreted update functions from the model
        // Decoding them all at once allows to do a single pass over the solver assertions.
        let uninterpreted_variables = self
            .problem
            .variables()
            .filter(|var| self.update_function(*var).as_uninterpreted().is_some())
            .collect::<Vec<_>>();
        let decoded_uninterpreted =
            self.decode_uninterpreted_functions(&uninterpreted_variables, solver, model)?;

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

// Implements "biased" user propagator that tells the solver to prefer "*" values in subspaces
// instead of 1/0.

// 1. Define the user context that we will pass back and forth to Z3.
// It holds our Z3 context and the bias map for the variables.
struct BiasPropagator {
    ctx: z3::Context,
    // Maps the variable ASTs to the target phase we want to bias
    bias_map: BTreeMap<z3_sys::Z3_ast, bool>,
}

// 2. We must provide minimal stubs for the base propagator callbacks.
unsafe extern "C" fn push_cb(_user_context: *mut c_void, _callback: Z3_solver_callback) {}

unsafe extern "C" fn pop_cb(
    _user_context: *mut c_void,
    _callback: Z3_solver_callback,
    _num_scopes: c_uint,
) {
}

unsafe extern "C" fn fresh_cb(user_context: *mut c_void, _ctx: Z3_context) -> *mut c_void {
    // When Z3 forks a sub-solver, we can reuse the same user context.
    user_context
}

// 3. Define the actual decide callback where the magic happens.
unsafe extern "C" fn decide_cb(
    user_context: *mut c_void,
    cb: z3_sys::Z3_solver_callback,
    app: z3_sys::Z3_ast,
    bit: c_uint,
    phase: bool, // Z3's default chosen phase for this split
) {
    // Reconstruct our state from the void pointer
    let state = unsafe { &*(user_context as *mut BiasPropagator) };

    // Look up if we registered a bias for this specific variable
    if let Some(&desired_phase) = state.bias_map.get(&app) {
        // If Z3's current plan is different from our bias, override it!
        if phase != desired_phase {
            // Tell Z3 to queue our desired phase instead
            unsafe {
                z3_sys::Z3_solver_next_split(
                    state.ctx.get_z3_context(),
                    cb,
                    app,
                    bit,
                    i32::from(desired_phase),
                );
            }
        }
    }
}
