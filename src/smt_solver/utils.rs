use anyhow::bail;
use z3::SortKind;

/// Check that this [`SortKind`] is either [`SortKind::Bool`] or [`SortKind::Int`].
///
/// In the future, we can add new types (e.g., bit-vectors).
pub(crate) fn check_is_supported_scalar(sort_kind: SortKind) -> anyhow::Result<()> {
    if sort_kind != SortKind::Bool && sort_kind != SortKind::Int {
        bail!("Invalid type: Expected `Bool` or `Int`, bot `{sort_kind:?}`")
    }
    Ok(())
}
