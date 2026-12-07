pub mod all_fixed_points_cegar;
pub mod bounded_int;
pub mod monotonicity;
pub mod projection_enumeration;
pub mod trap_spaces;

pub(crate) type FunctionName = String;

/// Z3 prints `WARNING: optimization with quantified constraints is not supported` when
/// `z3::Optimize` sees a quantified formula. The quantified encodings (monotonicity, trap spaces)
/// use quantifiers on purpose; the previous solver silenced the same warning.
fn silence_quantified_optimization_warning() {
    z3::set_global_param("warning", "false");
}
