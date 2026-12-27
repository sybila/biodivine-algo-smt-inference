use super::{Encoder, FreshStatesEncoder, UpdateFunctionSpec};
use crate::bn_inference::{InferenceProblem, UpdateFunctionDefinition};
use crate::smt_solver::{FnSpec, TypedAst};
use biodivine_lib_param_bn::VariableId;
use std::collections::BTreeMap;

impl<'a> FreshStatesEncoder<'a> {
    /// Wrap `inner` and add the given `states`, each with one fresh atom per variable of the
    /// problem. The names should be distinct, and should not be states of the problem, which
    /// they would shadow.
    pub fn new(inner: &'a dyn Encoder, states: &[&str]) -> Self {
        let problem = inner.problem();
        let states = states
            .iter()
            .map(|state| {
                let atoms = problem
                    .variables()
                    .map(|var| (var, problem[var].ast_type().new_fresh_const(state)))
                    .collect();
                (state.to_string(), atoms)
            })
            .collect();
        FreshStatesEncoder { inner, states }
    }

    /// The atoms of the fresh `state`, per variable.
    ///
    /// # Panics
    ///
    /// `state` must be one of the fresh states added by [`Self::new`].
    pub fn atoms(&self, state: &str) -> &BTreeMap<VariableId, TypedAst> {
        self.states
            .get(state)
            .unwrap_or_else(|| panic!("Precondition violation: `{state}` is not a fresh state."))
    }
}

impl Encoder for FreshStatesEncoder<'_> {
    fn problem(&self) -> &InferenceProblem {
        self.inner.problem()
    }

    fn state_atom(&self, state: &str, variable: VariableId) -> &TypedAst {
        match self.states.get(state) {
            Some(atoms) => &atoms[&variable],
            None => self.inner.state_atom(state, variable),
        }
    }

    fn update_function(&self, variable: VariableId) -> &UpdateFunctionDefinition {
        self.inner.update_function(variable)
    }

    fn mk_update_function_call(&self, variable: VariableId, args: &[TypedAst]) -> TypedAst {
        self.inner.mk_update_function_call(variable, args)
    }

    fn update_function_monotone_arguments(
        &self,
        variable: VariableId,
    ) -> Option<&std::collections::BTreeMap<usize, crate::smt_solver::Monotonicity>> {
        self.inner.update_function_monotone_arguments(variable)
    }

    fn encode_update_function_spec(
        &self,
        variable: VariableId,
        spec: FnSpec,
    ) -> UpdateFunctionSpec {
        self.inner.encode_update_function_spec(variable, spec)
    }
}
