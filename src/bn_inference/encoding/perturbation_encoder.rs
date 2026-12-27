use super::{Encoder, PerturbationEncoder, UpdateFunctionSpec};
use crate::bn_inference::{
    InferenceProblem, PerturbationEntry, PerturbationMode, PerturbationValue, PerturbedElement,
    UpdateFunctionDefinition,
};
use crate::smt_solver::FnSpec;
use crate::smt_solver::Monotonicity;
use crate::smt_solver::utils::{TypedAst, fold_and, fold_not, fold_or};
use biodivine_lib_param_bn::VariableId;
use std::borrow::Cow;
use std::collections::BTreeMap;
use z3::ast::Bool;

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

    /// The wild-type call with:
    /// 1. each perturbed regulator argument replaced by its value;
    /// 2. then the whole output replaced by its value, if `variable` itself is perturbed.
    ///
    /// For a candidate perturbation with selector `s`, a replacement is `ite(s, value, original)`.
    fn mk_update_function_call(&self, variable: VariableId, args: &[TypedAst]) -> TypedAst {
        let args = self.perturb_arguments(variable, args);

        let element = PerturbedElement::Variable(variable);
        let Some(entry) = self.entries.get(&element) else {
            return self.wild_type.mk_update_function_call(variable, &args);
        };
        let wild_type = || self.wild_type.mk_update_function_call(variable, &args);
        self.apply(element, entry, wild_type)
    }

    fn update_function_monotone_arguments(
        &self,
        variable: VariableId,
    ) -> Option<&BTreeMap<usize, Monotonicity>> {
        self.wild_type.update_function_monotone_arguments(variable)
    }

    /// Transforms the specification `spec` of the update function of `variable`:
    /// - a `must` output perturbation gives only a formula: "the value lies in the output
    ///   interval";
    /// - otherwise, the intervals of the perturbed regulators are replaced by their values, and a
    ///   candidate output perturbation adds a formula and makes the output interval trivial when
    ///   it is selected.
    ///
    /// The result then continues as the wild type: a specification for an uninterpreted function,
    /// a formula for a fully specified one.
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
        let output = PerturbedElement::Variable(variable);
        let output_entry = self.entries.get(&output);

        // "The replacement value lies in the output interval". This is all the specification says
        // about a replaced output: the perturbed update ignores its inputs, and the input box is
        // never empty.
        let value_in_output = |entry: &PerturbationEntry| {
            let value = as_bool(&self.value(output, entry));
            FnSpec::new(Vec::new(), spec.output().clone()).mk_condition(&[], &value)
        };

        // A `must` output perturbation: `f_v` is not used at all, only the value matters.
        if let Some(entry) = output_entry
            && entry.mode == PerturbationMode::Must
        {
            return UpdateFunctionSpec {
                specification: None,
                formula: Some(value_in_output(entry)),
            };
        }

        // Otherwise, replace each perturbed regulator's interval by its perturbed value (the
        // update function reads that value whatever the input): both bounds become the value, or,
        // for a candidate perturbation with selector `s`, `ite(s, value, bound)`.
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

        // A candidate output perturbation with selector `s` makes the perturbed update
        // `ite(s, value, f_v(x))`, so the condition splits into two parts:
        // - `s -> value in out`: a formula (`candidate_condition`);
        // - `!s -> the specification of f_v`: still a plain specification, with the output
        //   interval `[!s & low, s | high]`, which is `out` when `s` is off and trivial `[0, 1]`
        //   when `s` is on.
        // A specification with the output `[0, 1]` holds for every function: its lemmas hold
        // trivially and it fixes no point in the decoding, so the solver extensions need no
        // special case for `s`.
        let (low, high) = spec.output().clone();
        let (output_interval, candidate_condition) = match output_entry {
            Some(entry) => {
                let s = self.selector(output);
                // Folded, so that the truly constant bounds stay syntactically constant (since
                // some optimizations are applied syntactically only).
                let low = fold_and(&fold_not(s), &low);
                let high = fold_or(s, &high);
                ((low, high), Some(s.implies(value_in_output(entry))))
            }
            None => ((low, high), None),
        };

        // Continue as the wild type: an uninterpreted function keeps the specification, a fully
        // specified one turns it into a formula, which then reads the replaced regulator values.
        let perturbed = FnSpec::new(args, output_interval);
        let mut encoded = self
            .wild_type
            .encode_update_function_spec(variable, perturbed);
        if let Some(condition) = candidate_condition {
            encoded.formula = Some(match encoded.formula {
                Some(formula) => Bool::and(&[formula, condition]),
                None => condition,
            });
        }
        encoded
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

    /// The value of a perturbed `element`. For a candidate perturbation,
    /// `ite(selector, value, original())`.
    fn apply(
        &self,
        element: PerturbedElement,
        entry: &PerturbationEntry,
        original: impl FnOnce() -> TypedAst,
    ) -> TypedAst {
        let perturbed = self.value(element, entry);
        match entry.mode {
            PerturbationMode::Must => perturbed,
            PerturbationMode::May => TypedAst::ite(self.selector(element), &perturbed, &original())
                .expect(
                    "Correctness violation: Perturbed value and original have different types.",
                ),
        }
    }

    /// The replacement value of a perturbed `element`: the fixed constant or symbolic atom
    /// (without the selector of a candidate perturbation).
    fn value(&self, element: PerturbedElement, entry: &PerturbationEntry) -> TypedAst {
        match entry.value {
            PerturbationValue::Fixed(value) => self.problem()[element.value_variable()]
                .ast_type()
                .new_value(value),
            PerturbationValue::Inferred => self
                .symbols
                .get(&element)
                .and_then(|it| it.atom.clone())
                .expect("Correctness violation: Inferred value has no atom."),
        }
    }

    /// The selector of a candidate perturbation of `element`.
    fn selector(&self, element: PerturbedElement) -> &Bool {
        self.symbols
            .get(&element)
            .and_then(|it| it.selector.as_ref())
            .expect("Correctness violation: Candidate perturbation has no selector.")
    }
}
