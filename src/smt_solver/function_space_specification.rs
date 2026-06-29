use crate::smt_solver::typed_ast::TypedAst;

/// A single input-space and output-value specification for an update function.
/// It consists of the input space bounds (low and high vectors) and the output value
/// bounds (low and high atoms).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionSpaceSpecification {
    /// Atoms specifying the input space's low state (one for each argument).
    pub args_low: Vec<TypedAst>,
    /// Atoms specifying the input space's high state (one for each argument).
    pub args_high: Vec<TypedAst>,
    /// Atom specifying the output value's low bound.
    pub out_low: TypedAst,
    /// Atom specifying the output value's high bound.
    pub out_high: TypedAst,
}

impl FunctionSpaceSpecification {
    pub fn new(
        args_low: &[TypedAst],
        args_high: &[TypedAst],
        out_low: &TypedAst,
        out_high: &TypedAst,
    ) -> Self {
        Self {
            args_low: args_low.to_vec(),
            args_high: args_high.to_vec(),
            out_low: out_low.clone(),
            out_high: out_high.clone(),
        }
    }
}
