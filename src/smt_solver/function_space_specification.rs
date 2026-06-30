use crate::smt_solver::Monotonicity;
use crate::smt_solver::typed_ast::{TypedAst, TypedAstInterval};
use std::collections::BTreeMap;

/// A single input-space and output-value specification for an update function.
/// It consists of the input space bounds (low and high vectors) and the output value
/// bounds (low and high atoms).
#[derive(Clone, Debug, PartialEq, Eq)]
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

    /// Create a monotone function space specification from this specification and
    /// the given argument monotonicity.
    pub fn extend_with_monotonicity(
        self,
        arg_monotonicity: &BTreeMap<usize, Monotonicity>,
    ) -> MonotoneFnSpec {
        MonotoneFnSpec::new(&self, arg_monotonicity)
    }
}

/// A function space specification extended according to argument monotonicity.
///
/// `original` keeps the declared specification unchanged. `up` and `down` contain
/// argument-space variants where monotone argument bounds are replaced with constants
/// according to their monotonicity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MonotoneFnSpec {
    pub original: FnSpec,
    pub up: FnSpec,
    pub down: FnSpec,
}

impl MonotoneFnSpec {
    pub fn new(original: &FnSpec, argument_monotonicity: &BTreeMap<usize, Monotonicity>) -> Self {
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
                    *up_arg = up_arg.with_low(&one);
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
}
