use super::{Encoder, PerturbationEncoder, UpdateFunctionSpec};
use crate::bn_inference::{
    InferenceProblem, PerturbationEntry, PerturbationMode, PerturbationValue, PerturbedElement,
    UpdateFunctionDefinition,
};
use crate::smt_solver::FnSpec;
use crate::smt_solver::utils::TypedAst;
use biodivine_lib_param_bn::VariableId;
use std::borrow::Cow;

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

    /// Transforms the specification `spec` of the update function of `variable` either 1) into a
    /// formula (with no function symbols) if the output of `variable` is perturbed, or 2) pins
    /// the perturbed regulators to their perturbed values and continues as the wild type (which
    /// keeps the specification of an uninterpreted function and turns that of a fully specified
    /// one into a formula).
    fn encode_update_function_spec(
        &self,
        variable: VariableId,
        spec: FnSpec,
    ) -> UpdateFunctionSpec {
        let as_bool = |ast: &TypedAst| {
            ast.as_bool()
                .expect("Precondition violation: Specifications are Boolean only.")
                .clone()
        };

        // If the output of `variable` is perturbed, it does not depend on the inputs, so the
        // specification only requires the value to lie in the output interval. This works
        // because the input intervals are guaranteed to be *non-empty*.
        let element = PerturbedElement::Variable(variable);
        if let Some(entry) = self.entries.get(&element) {
            // TODO: Update once we allow candidate perturbations.
            assert_eq!(
                entry.mode,
                PerturbationMode::Must,
                "Precondition violation: A candidate perturbation of `{}` has no single output value.",
                self.problem()[variable].name
            );
            let value = self.apply(element, entry, || {
                unreachable!("A `must` perturbation does not use the original value.")
            });
            let output = FnSpec::new(Vec::new(), spec.output().clone());
            return UpdateFunctionSpec::Formula(output.mk_condition(&[], &as_bool(&value)));
        }

        // Otherwise, replace each perturbed regulator's interval by its perturbed value (the
        // update function reads that value whatever the input): both bounds become the value, or,
        // for a candidate perturbation with selector `s`, `ite(s, value, bound)`. Then continue as the wild type.
        // For a fully specified function, the resulting formula then reads the replaced values.
        let (lows, highs): (Vec<_>, Vec<_>) = spec
            .arguments()
            .iter()
            .map(|(low, high)| (TypedAst::Bool(low.clone()), TypedAst::Bool(high.clone())))
            .unzip();
        let lows = self.perturb_arguments(variable, &lows);
        let highs = self.perturb_arguments(variable, &highs);
        let args = lows
            .iter()
            .zip(highs.iter())
            .map(|(low, high)| (as_bool(low), as_bool(high)))
            .collect();
        let perturbed = FnSpec::new(args, spec.output().clone());
        self.wild_type
            .encode_update_function_spec(variable, perturbed)
    }
}

impl PerturbationEncoder<'_> {
    /// Replace the regulator arguments of `target` that this perturbation perturbs. The
    /// arguments are only copied if `target` has a perturbed regulation.
    fn perturb_arguments<'b>(
        &self,
        target: VariableId,
        args: &'b [TypedAst],
    ) -> Cow<'b, [TypedAst]> {
        let Some(regulations) = self.regulations.get(&target) else {
            return Cow::Borrowed(args);
        };
        let mut args = args.to_vec();
        for (index, element, entry) in regulations {
            let original = args[*index].clone();
            args[*index] = self.apply(*element, entry, || original);
        }
        Cow::Owned(args)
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
