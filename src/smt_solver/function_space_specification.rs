use crate::smt_solver::typed_ast::{TypedAst, TypedAstInterval};

/// A single input-space and output-value specification for an update function.
/// It consists of the input space bounds (low and high vectors) and the output value
/// bounds (low and high atoms).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionSpaceSpecification {
    /// Intervals specifying the input space bounds, one for each argument.
    pub args: Vec<TypedAstInterval>,
    /// Interval specifying the output value bounds.
    pub out: TypedAstInterval,
}

impl FunctionSpaceSpecification {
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
}
