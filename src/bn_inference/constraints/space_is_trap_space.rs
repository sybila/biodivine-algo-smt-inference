use crate::bn_inference::constraints::check_space_exists;
use crate::bn_inference::{
    Encoder, FreshStatesEncoder, InferenceConstraint, InferenceProblem, ProblemEncoder,
    UpdateFunctionDefinition,
};
use crate::smt_solver::utils::MapDynAst;
use crate::smt_solver::{FnSpec, FunctionDataRegistry, Solver, TypedAst};
use biodivine_lib_param_bn::VariableId;
use log::info;
use std::collections::BTreeMap;
use z3::ast::{Bool, forall_const};

/// The fresh state over which the update of a fully specified function is quantified.
const TRAP_SPACE_INPUT_STATE: &str = "__trap_space_input";

/// Requires a space to be a trap space: every update function maps inputs in the space
/// (projected to its regulators) back into the space (projected to its output variable).
/// Currently **Boolean** models only, no soft variant, and rejected under perturbations.
///
/// The space is never empty (`low <= high` is asserted for every variable). If we want to make
/// a trap space optional, we can do that with a selector in the future.
///
/// Uninterpreted update functions get a subspace specification ([`FnSpec`]), enforced by a
/// trap-space extension. Fully specified ones have no function symbol, so their condition is
/// asserted here directly (`mk_fully_specified_condition`).
///
// TODO: Support perturbed networks: most perturbations reduce to specifications of `f_v` with
//       other bounds (a perturbed regulation `r -> v` fixes the bounds of `r`, a perturbed `v`
//       drops `f_v`, a candidate uses `ite(selector, value, bound)`); a candidate on the output
//       of `v` needs a guarded specification.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SpaceIsTrapSpace {
    space: String,
}

impl SpaceIsTrapSpace {
    pub fn new(space: &str) -> Self {
        SpaceIsTrapSpace {
            space: space.to_string(),
        }
    }

    pub fn space(&self) -> &str {
        &self.space
    }

    /// The `(low, high)` bounds of `variable` in the space.
    fn bounds(&self, encoder: &dyn Encoder, variable: VariableId) -> (Bool, Bool) {
        let space = encoder
            .problem()
            .get_space(&self.space)
            .expect("Correctness violation: Space does not exist.");
        let bound = |state: &str| {
            encoder
                .state_atom(state, variable)
                .as_bool()
                .expect("Correctness violation: Space atoms must be `Bool`.")
                .clone()
        };
        (bound(space.low()), bound(space.high()))
    }

    /// The subspace specification of the update function of `variable`: inputs in the space
    /// (projected to its regulators, in argument order) give an output in the space.
    fn mk_specification(&self, encoder: &dyn Encoder, variable: VariableId) -> FnSpec {
        let args = encoder.problem()[variable]
            .regulators_iter()
            .map(|regulator| self.bounds(encoder, regulator))
            .collect();
        FnSpec::new(args, self.bounds(encoder, variable))
    }

    /// The trap-space condition for a fully specified update function of `variable`:
    ///
    /// `forall x: (x in box) -> (f_v(x) in out)`
    ///
    /// where `x` are the atoms of the regulators of `variable` in the fresh state `input` (bound
    /// by the quantifier), and `f_v(x)` is the update expression of `variable` with its
    /// arguments replaced by `x` ([`Encoder::mk_update_function_call`]). **The formula has no
    /// function symbols**: only the space atoms remain free, so its truth only depends on the
    /// space. Without regulators, there is no quantifier, only the output condition.
    ///
    /// # Panics
    ///
    /// The update function of `variable` must be fully specified, and every atom `Bool`.
    ///
    // TODO: Under the instantiated encodings, this quantified formula is asserted next to the
    //       instantiation lemmas of the monotonicity and trap-space extensions (which only see
    //       applications of uninterpreted functions). We should formally prove that this combination
    //       is correct (this should hold because the quantified formula has no function symbols, but
    //       the shared atoms may require some reasoning).
    fn mk_fully_specified_condition(
        &self,
        encoder: &dyn Encoder,
        input: &BTreeMap<VariableId, TypedAst>,
        variable: VariableId,
    ) -> Bool {
        let as_bool = |ast: &TypedAst| {
            ast.as_bool()
                .expect("Correctness violation: Space atoms must be `Bool`.")
                .clone()
        };
        let args = encoder.problem()[variable]
            .regulators_iter()
            .map(|regulator| input[&regulator].clone())
            .collect::<Vec<_>>();

        // The update expression with the regulators replaced by `x` (no function symbol).
        let output = as_bool(&encoder.mk_update_function_call(variable, &args));
        let args = args.iter().map(as_bool).collect::<Vec<_>>();

        let condition = self
            .mk_specification(encoder, variable)
            .mk_condition(&args, &output);
        if args.is_empty() {
            condition
        } else {
            forall_const(&args.iter().dyn_vec(), &[], &condition)
        }
    }

    /// Add the subspace specification for every uninterpreted update function to
    /// `function_data`. Fully specified functions are asserted directly instead (see
    /// [`Self::mk_fully_specified_condition`]).
    ///
    /// This is intended to be called from [`ProblemEncoder::prepare`], after all monotone
    /// arguments are registered.
    pub(crate) fn register_specifications(
        &self,
        encoder: &ProblemEncoder,
        function_data: &mut FunctionDataRegistry,
    ) -> Result<(), anyhow::Error> {
        info!("Configuring: space `{}` is a trap space.", self.space);

        for variable in encoder.problem.variables() {
            let Some(declaration) = encoder.update_function(variable).as_uninterpreted() else {
                continue;
            };
            function_data
                .get_mut(&declaration.name())
                .expect("Correctness violation: Uninterpreted function must be declared.")
                .add_specification(self.mk_specification(encoder, variable))?;
        }
        Ok(())
    }
}

impl InferenceConstraint for SpaceIsTrapSpace {
    /// Checks that the space is declared in the problem.
    fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        check_space_exists(problem, &self.space)?;
        Ok(())
    }

    /// Only assert `low <= high` for every variable (so that the space is never empty), and
    /// assert the trap-space condition for every fully specified update function
    /// (`mk_fully_specified_condition`). Uninterpreted update functions **get
    /// nothing here**: their specifications are enforced by a trap-space extension.
    fn assert_self(&self, encoder: &dyn Encoder, solver: &mut Solver) -> Result<(), anyhow::Error> {
        info!(
            "Asserting: space `{}` is not empty (the trap-space specification itself will be enforced by the solver extensions).",
            self.space
        );

        // Fresh state for quantifying over the inputs of the fully specified update functions.
        let fresh = FreshStatesEncoder::new(encoder, &[TRAP_SPACE_INPUT_STATE]);
        let input = fresh.atoms(TRAP_SPACE_INPUT_STATE);

        let mut conjuncts = Vec::new();
        for variable in encoder.problem().variables() {
            // The space is never empty at `variable`.
            let (low, high) = self.bounds(encoder, variable);
            conjuncts.push(low.implies(&high));

            // A fully specified update has no function symbol to attach a specification to, so
            // its condition is asserted directly: a propositional formula over the space atoms,
            // quantified over the inputs. This is also done under the instantiated encodings (see
            // the TODO below on `mk_fully_specified_condition`).
            if let UpdateFunctionDefinition::FullySpecified(_) = encoder.update_function(variable) {
                info!(
                    "Asserting: the fully specified update function of `{}` is trapped in space `{}`.",
                    encoder.problem()[variable].name,
                    self.space
                );
                conjuncts.push(self.mk_fully_specified_condition(encoder, input, variable));
            }
        }
        solver.assert(&Bool::and(&conjuncts))?;
        Ok(())
    }
}
