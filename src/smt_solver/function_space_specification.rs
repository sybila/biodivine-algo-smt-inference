use crate::smt_solver::typed_ast::{AstType, TypedAst, TypedAstInterval};
use crate::smt_solver::{
    Monotonicity, model_eval_fn_spec_args, model_eval_fn_spec_output, model_eval_int_function,
    signature_is_boolean,
};
use std::collections::BTreeMap;
use z3::Model;
use z3::ast::Bool;

/// A single input-space and output-value specification for an update function.
/// It consists of the input space bounds (low and high vectors) and the output value
/// bounds (low and high atoms).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FnSpec {
    /// Intervals specifying the input space bounds, one for each argument.
    pub args: Vec<TypedAstInterval>,
    /// Interval specifying the output value bounds.
    pub out: TypedAstInterval,
}

impl FnSpec {
    pub fn new(args: &[TypedAstInterval], out: &TypedAstInterval) -> Self {
        Self {
            args: args.to_vec(),
            out: out.clone(),
        }
    }

    pub fn from_bounds(
        args_low: &[TypedAst],
        args_high: &[TypedAst],
        out_low: &TypedAst,
        out_high: &TypedAst,
    ) -> Self {
        assert_eq!(args_low.len(), args_high.len());

        let args = args_low
            .iter()
            .zip(args_high)
            .map(|(low, high)| TypedAstInterval::new(low, high))
            .collect::<Vec<_>>();

        Self {
            args,
            out: TypedAstInterval::new(out_low, out_high),
        }
    }

    /// Returns true if this specification's non-conflicting lemma with `other` is violated in
    /// `model`, i.e. all input intervals intersect position-wise but the output intervals do not.
    pub fn non_conflicting_lemma_violated_in_model(&self, other: &FnSpec, model: &Model) -> bool {
        let args_intersect = self.args.iter().zip(&other.args).all(|(arg, other_arg)| {
            let arg_bounds = arg
                .eval_in(model)
                .expect("Precondition violation: Argument cannot be evaluated.")
                .as_value_bounds()
                .expect("Precondition violation: Argument bounds cannot be evaluated.");
            let other_arg_bounds = other_arg
                .eval_in(model)
                .expect("Precondition violation: Argument cannot be evaluated.")
                .as_value_bounds()
                .expect("Precondition violation: Argument bounds cannot be evaluated.");
            boolean_value_bounds_intersect_in_model(arg_bounds, other_arg_bounds)
        });

        if !args_intersect {
            return false;
        }

        let output_bounds = model_eval_fn_spec_output(self, model);
        let other_output_bounds = model_eval_fn_spec_output(other, model);
        !boolean_value_bounds_intersect_in_model(output_bounds, other_output_bounds)
    }

    /// Build a non-conflicting lemma for two function specifications.
    ///
    /// The lemma has the form: if the input intervals intersect position-wise, then the
    /// output intervals intersect.
    pub fn mk_non_conflicting_lemma(&self, other: &FnSpec) -> Bool {
        assert_eq!(self.args.len(), other.args.len());

        let assumptions = self
            .args
            .iter()
            .zip(&other.args)
            .map(|(arg, other_arg)| arg.intersects_bool(other_arg))
            .collect::<Vec<_>>();

        let consequent = self.out.intersects_bool(&other.out);

        if assumptions.is_empty() {
            consequent
        } else {
            Bool::and(&assumptions).implies(&consequent)
        }
    }

    /// Returns true if the given function application violates this specification in the given
    /// model, i.e. the arguments are within the input space bounds but the output is outside
    /// the output bounds.
    pub fn application_violates_in_model(&self, app: &TypedAst, model: &Model) -> bool {
        let (args, output) = model_eval_int_function(app, model);
        let arg_bounds = model_eval_fn_spec_args(self, model);
        let out_bounds = model_eval_fn_spec_output(self, model);

        let args_in_space = args
            .iter()
            .zip(arg_bounds)
            .all(|(arg, (low, high))| low <= *arg && *arg <= high);
        let output_in_bounds = out_bounds.0 <= output && output <= out_bounds.1;

        args_in_space && !output_in_bounds
    }

    /// Build a lemma which states that if the given function application's arguments are within the input space
    /// bounds of this specification, then the function output must be within the output bounds.
    pub fn mk_application_in_space_lemma(&self, app: &TypedAst) -> Bool {
        assert!(app.as_dyn_ref().is_app());
        let app_args = app
            .typed_children()
            .expect("Correctness violation: Invalid argument types.");
        assert_eq!(app_args.len(), self.args.len());

        let assumptions = app_args
            .into_iter()
            .zip(&self.args)
            .map(|(arg, interval_arg)| {
                let low_le_arg = interval_arg
                    .low()
                    .le(&arg)
                    .expect("Correctness violation: Invalid function argument types.");
                let arg_le_high = arg
                    .le(interval_arg.high())
                    .expect("Correctness violation: Invalid function argument types.");
                Bool::and(&[low_le_arg, arg_le_high])
            })
            .collect::<Vec<_>>();

        let low_le_app = self
            .out
            .low()
            .le(app)
            .expect("Correctness violation: Invalid function output types.");
        let app_le_high = app
            .le(self.out.high())
            .expect("Correctness violation: Invalid function output types.");
        let consequent = Bool::and(&[low_le_app, app_le_high]);

        if assumptions.is_empty() {
            consequent
        } else {
            Bool::and(&assumptions).implies(&consequent)
        }
    }

    /// Assert that the function specification has the given input space arity.
    pub fn assert_valid_arity(&self, arity: usize) {
        assert_eq!(self.args.len(), arity);
    }

    /// Get an iterator over the argument bounds (low and high) for each argument.
    pub fn argument_bounds(&self) -> impl Iterator<Item = &TypedAstInterval> {
        self.args.iter()
    }

    /// Get the output bounds (low and high) for the specified output interval.
    pub fn output_bounds(&self) -> &TypedAstInterval {
        &self.out
    }

    /// Get the argument types of this function specification.
    pub fn signature(&self) -> (Vec<AstType>, AstType) {
        (
            self.args.iter().map(|arg| arg.ast_type()).collect(),
            self.output_type(),
        )
    }

    /// Get the output type of this function specification.
    pub fn output_type(&self) -> AstType {
        self.out.ast_type()
    }

    /// Check if this function specification corresponds to a Boolean function.
    pub fn is_boolean(&self) -> bool {
        let signature = self.signature();
        signature_is_boolean(&signature)
    }

    /// Check if this function specification has Boolean arguments.
    pub fn has_boolean_arguments(&self) -> bool {
        let (args, _) = self.signature();
        args.iter().any(|arg| arg == &AstType::Bool)
    }

    /// Check if this function specification has Boolean output.
    pub fn has_boolean_output(&self) -> bool {
        let (_, output) = self.signature();
        output == AstType::Bool
    }

    /// Create a monotone function space specification from this specification and
    /// the given argument monotonicity.
    pub fn extend_with_monotonicity_boolean(
        self,
        arg_monotonicity: &BTreeMap<usize, Monotonicity>,
    ) -> MonotoneFnSpec {
        MonotoneFnSpec::new_boolean(&self, arg_monotonicity)
    }
}

/// A function space specification extended according to argument monotonicity.
///
/// `original` keeps the declared specification unchanged. `up` and `down` contain
/// argument-space variants where monotone argument bounds are replaced with constants
/// according to their monotonicity.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MonotoneFnSpec {
    pub original: FnSpec,
    pub up: FnSpec,
    pub down: FnSpec,
}

impl MonotoneFnSpec {
    /// Create a new monotone function space specification for a Boolean function.
    ///
    /// TODO: Currently, this only supports Boolean function specifications.
    ///       This can be lifted in the future to handle non-Boolean functions but we
    ///       would need to provide min-max int bounds for the arguments and output.
    pub fn new_boolean(
        original: &FnSpec,
        argument_monotonicity: &BTreeMap<usize, Monotonicity>,
    ) -> Self {
        assert!(original.is_boolean());

        let mut up_args = original.args.clone();
        let mut down_args = original.args.clone();

        for (&arg_index, monotonicity) in argument_monotonicity {
            let up_arg = up_args
                .get_mut(arg_index)
                .expect("Monotone argument index must be within function arity.");
            let down_arg = down_args
                .get_mut(arg_index)
                .expect("Monotone argument index must be within function arity.");
            let zero = up_arg.ast_type().new_value(0);
            let one = up_arg.ast_type().new_value(1);

            match monotonicity {
                Monotonicity::Positive => {
                    *up_arg = up_arg.with_high(&one);
                    *down_arg = down_arg.with_low(&zero);
                }
                Monotonicity::Negative => {
                    *up_arg = up_arg.with_low(&zero);
                    *down_arg = down_arg.with_high(&one);
                }
            }
        }

        let out_zero = original.out.ast_type().new_value(0);
        let out_one = original.out.ast_type().new_value(1);
        let up_out = original.out.with_high(&out_one);
        let down_out = original.out.with_low(&out_zero);

        Self {
            original: original.clone(),
            up: FnSpec::new(&up_args, &up_out),
            down: FnSpec::new(&down_args, &down_out),
        }
    }

    /// All function space variants: original, up, and down.
    pub fn all_specs(&self) -> [&FnSpec; 3] {
        [&self.original, &self.up, &self.down]
    }

    /// Get the argument and output types of this function specification.
    pub fn signature(&self) -> (Vec<AstType>, AstType) {
        self.original.signature()
    }

    /// Get the output type of this function specification.
    pub fn output_type(&self) -> AstType {
        self.original.output_type()
    }

    /// Build the two symmetric non-conflicting lemmas for monotone specifications.
    ///
    /// Each lemma is of the form: if the input intervals intersect position-wise, then the
    /// output intervals intersect. The first compares `self.up` with `other.down`, and the
    /// second compares `other.up` with `self.down`.
    pub fn mk_non_conflicting_lemmas(&self, other: &MonotoneFnSpec) -> (Bool, Bool) {
        let up1_down2 = self.up.mk_non_conflicting_lemma(&other.down);
        let up2_down1 = other.up.mk_non_conflicting_lemma(&self.down);
        (up1_down2, up2_down1)
    }

    /// Return true if this pair of monotone specifications can require non-conflicting lemmas.
    ///
    /// If both specifications have the same constant boolean output (i.e., `low=high`), then they
    /// cannot conflict with each other.
    ///
    /// Note that specifications with [0,1] output are dropped automatically so we dont consider them.
    pub fn needs_non_conflicting_lemmas(&self, other: &MonotoneFnSpec) -> bool {
        !matches!(
            (
                self.original.out.as_value_bounds(),
                other.original.out.as_value_bounds(),
            ),
            (Some((self_low, self_high)), Some((other_low, other_high)))
                if self_low == self_high && other_low == other_high && self_low == other_low
        )
    }

    /// Build two lemmas relating the given function application to the monotone variants of this
    /// specification.
    ///
    /// Each lemma has the form: if the function application's arguments are within the input space
    /// bounds of this specification, then the function output must be within the output bounds.
    /// The first lemma is for the monotone down variant, and the second is for the monotone up variant.
    pub fn mk_application_in_space_lemmas(&self, app: &TypedAst) -> (Bool, Bool) {
        let in_down_space = self.down.mk_application_in_space_lemma(app);
        let in_up_space = self.up.mk_application_in_space_lemma(app);
        (in_down_space, in_up_space)
    }

    /// Build the application-in-space lemmas for the monotone `down` and `up` variants that the
    /// given function application violates in the given model.
    ///
    /// A variant is violated when the application's evaluated arguments are within the variant's
    /// input space bounds, but its evaluated output is outside the variant's output bounds.
    ///
    /// An empty vector is returned if the application does not violate any of the variants.
    pub fn violated_application_in_space_lemmas(&self, app: &TypedAst, model: &Model) -> Vec<Bool> {
        let mut lemmas = Vec::new();
        if self.down.application_violates_in_model(app, model) {
            lemmas.push(self.down.mk_application_in_space_lemma(app));
        }
        if self.up.application_violates_in_model(app, model) {
            lemmas.push(self.up.mk_application_in_space_lemma(app));
        }
        lemmas
    }

    /// Build the non-conflicting lemmas between this specification and `other` that are violated
    /// in the given `model`.
    ///
    /// An empty vector is returned if the specifications do not conflict in the model.
    pub fn violated_non_conflicting_lemmas(
        &self,
        other: &MonotoneFnSpec,
        model: &Model,
    ) -> Vec<Bool> {
        let mut lemmas = Vec::new();
        if self
            .up
            .non_conflicting_lemma_violated_in_model(&other.down, model)
        {
            lemmas.push(self.up.mk_non_conflicting_lemma(&other.down));
        }
        if other
            .up
            .non_conflicting_lemma_violated_in_model(&self.down, model)
        {
            lemmas.push(other.up.mk_non_conflicting_lemma(&self.down));
        }
        lemmas
    }
}

/// Returns true if two Boolean value bounds intersect in the same way as [`TypedAstInterval::intersects_bool`].
fn boolean_value_bounds_intersect_in_model(
    (low1, high1): (u32, u32),
    (low2, high2): (u32, u32),
) -> bool {
    let self_singleton = low1 == high1;
    let other_singleton = low2 == high2;
    if self_singleton && other_singleton {
        high1 == low2
    } else {
        true
    }
}
