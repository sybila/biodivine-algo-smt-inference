use super::{Encoder, PerturbationEncoder};
use crate::bn_inference::{InferenceProblem, PerturbationValue, UpdateFunctionDefinition};
use crate::smt_solver::utils::TypedAst;
use biodivine_lib_param_bn::VariableId;

impl Encoder for PerturbationEncoder<'_> {
    fn problem(&self) -> &InferenceProblem {
        &self.wild_type.problem
    }

    fn state_atom(&self, state: &str, variable: VariableId) -> &TypedAst {
        self.wild_type.state_atom(state, variable)
    }

    fn update_function(&self, _variable: VariableId) -> &UpdateFunctionDefinition {
        // Only properties that read the function declaration call this. Those properties are
        // not declared under a perturbation.
        unimplemented!("PerturbationEncoder::update_function semantics is not finalized.")
    }

    fn mk_update_function_call(&self, variable: VariableId, args: &[TypedAst]) -> TypedAst {
        match self.values.get(&variable) {
            Some(PerturbationValue::Fixed(value)) => {
                self.problem()[variable].ast_type().new_value(*value)
            }
            Some(PerturbationValue::Inferred) => self
                .symbols
                .get(&variable)
                .expect("Correctness violation: Inferred value has no symbol.")
                .clone(),
            None => self.wild_type.mk_update_function_call(variable, args),
        }
    }
}
