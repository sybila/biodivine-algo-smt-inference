use super::{Encoder, PerturbationEncoder};
use crate::bn_inference::{
    InferenceProblem, PerturbationMode, PerturbationValue, UpdateFunctionDefinition,
};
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
        // The update function call is the same as the wild type, unless the variable is listed
        // under a perturbation. In that case, it is `ite(selector, clamp, wild-type update)`,
        // where the selector is a Boolean constant also owned by the [`ProblemEncoder`].

        let Some(entry) = self.entries.get(&variable) else {
            return self.wild_type.mk_update_function_call(variable, args);
        };
        let perturbation_symbol = self.symbols.get(&variable);
        let perturbed = match entry.value {
            PerturbationValue::Fixed(value) => self.problem()[variable].ast_type().new_value(value),
            PerturbationValue::Inferred => perturbation_symbol
                .and_then(|it| it.atom.clone())
                .expect("Correctness violation: Inferred value has no atom."),
        };
        match entry.mode {
            PerturbationMode::Must => perturbed,
            PerturbationMode::May => {
                let selector = perturbation_symbol
                    .and_then(|it| it.selector.as_ref())
                    .expect("Correctness violation: Candidate has no selector.");
                let wild_type = self.wild_type.mk_update_function_call(variable, args);
                TypedAst::ite(selector, &perturbed, &wild_type).expect(
                    "Correctness violation: Perturbed value and update have different types.",
                )
            }
        }
    }
}
