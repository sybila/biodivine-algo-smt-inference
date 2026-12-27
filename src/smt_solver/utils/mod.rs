use anyhow::bail;
use z3::SortKind;

mod boolean_box;
mod decode;
mod extract;
mod fold;
mod int_function;
mod model_eval;
mod rewrite;
mod typed_ast;

pub use boolean_box::{
    BooleanBoxExtremes, boolean_box_extremes, is_monotone_argument, non_monotone_arity,
};
pub use decode::decode_function;
pub use extract::{
    FunctionApplications, collect_function_applications, extract_function_applications,
    extract_function_type_signature, extract_int_functions, extract_specific_function_applications,
};
pub use fold::{fold_and, fold_not, fold_or};
pub use int_function::{CmpOp, IntAtom, IntFunction};
pub use model_eval::{
    EvaluatedAppTable, EvaluatedSpecTable, build_app_table, build_spec_table, model_eval_bool,
    model_eval_int_function,
};
pub use rewrite::specialize_formula;
pub use typed_ast::{AstType, MapDynAst, TypedAst};

/// Polarity of a monotone function argument.
///
/// Lives here so [`IntFunction`] does not depend on solver extensions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Monotonicity {
    Positive,
    Negative,
}

/// Check that this [`SortKind`] is either [`SortKind::Bool`] or [`SortKind::Int`].
///
/// In the future, we can add new types (e.g., bit-vectors).
pub(crate) fn check_is_supported_scalar(sort_kind: SortKind) -> anyhow::Result<()> {
    if sort_kind != SortKind::Bool && sort_kind != SortKind::Int {
        bail!("Invalid type: Expected `Bool` or `Int`, but `{sort_kind:?}`")
    }
    Ok(())
}
