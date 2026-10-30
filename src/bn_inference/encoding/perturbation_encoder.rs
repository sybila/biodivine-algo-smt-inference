use super::{Encoder, PerturbationEncoder};
use crate::bn_inference::{
    InferenceProblem, PerturbationEntry, PerturbationMode, PerturbationValue, PerturbedElement,
    UpdateFunctionDefinition,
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
        // Only regulation constraints read the function declaration, and
        // `InferenceProblem::assert_perturbed_dyn_constraint` rejects them under a perturbation.
        unimplemented!("PerturbationEncoder::update_function semantics is not finalized.")
    }

    fn mk_update_function_call(&self, variable: VariableId, args: &[TypedAst]) -> TypedAst {
        // First, perturbed regulations of `variable` replace their regulator argument. Then, if
        // `variable` itself is listed, its output is replaced as well. Both use
        // `ite(selector, value, original)` for a candidate.
        let args = self.perturb_arguments(variable, args);

        let element = PerturbedElement::Variable(variable);
        let Some(entry) = self.entries.get(&element) else {
            return self.wild_type.mk_update_function_call(variable, &args);
        };
        let wild_type = || self.wild_type.mk_update_function_call(variable, &args);
        self.apply(element, entry, wild_type)
    }
}

impl PerturbationEncoder<'_> {
    /// Replace the regulator arguments of `target` that this perturbation perturbs.
    fn perturb_arguments(&self, target: VariableId, args: &[TypedAst]) -> Vec<TypedAst> {
        let mut args = args.to_vec();
        for (element, entry) in self.entries {
            let PerturbedElement::Regulation {
                regulator,
                target: regulated,
            } = *element
            else {
                continue;
            };

            if regulated != target {
                continue;
            }

            let index = self.problem()[target]
                .regulator_index(regulator)
                .expect("Correctness violation: Perturbed regulation does not exist.");
            let original = args[index].clone();
            args[index] = self.apply(*element, entry, || original);
        }
        args
    }

    /// The value of a perturbed `element`. For a candidate, `ite(selector, value, original())`.
    fn apply(
        &self,
        element: PerturbedElement,
        entry: &PerturbationEntry,
        original: impl FnOnce() -> TypedAst,
    ) -> TypedAst {
        let symbols = self.symbols.get(&element);
        let perturbed = match entry.value {
            PerturbationValue::Fixed(value) => self.problem()[element.value_variable()]
                .ast_type()
                .new_value(value),
            PerturbationValue::Inferred => symbols
                .and_then(|it| it.atom.clone())
                .expect("Correctness violation: Inferred value has no atom."),
        };
        match entry.mode {
            PerturbationMode::Must => perturbed,
            PerturbationMode::May => {
                let selector = symbols
                    .and_then(|it| it.selector.as_ref())
                    .expect("Correctness violation: Candidate has no selector.");
                TypedAst::ite(selector, &perturbed, &original()).expect(
                    "Correctness violation: Perturbed value and original have different types.",
                )
            }
        }
    }
}
