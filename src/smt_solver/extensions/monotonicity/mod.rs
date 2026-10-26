use crate::smt_solver::SolverExtension;
use downcast_rs::impl_downcast;

/// Registry for function monotonicity specifications used by the different monotonicity extensions.
mod function_monotonicity_registry;
/// Motonicity lemma creation logic used by both eager and lazy instantiated monotonicity extensions.
mod lemma_generation;
/// Monotonicity constraint representation.
mod monotonicity_constraint;

mod instantiated_eager_monotonicity;
mod instantiated_lazy_monotonicity;
mod quantified_aggregated_monotonicity;
mod quantified_individual_monotonicity;

// Helper structs and enums
pub use function_monotonicity_registry::FunctionMonotonicityRegistry;
pub use monotonicity_constraint::{FunctionMonotonicity, MonotonicityConstraint};

// Solver extensions dealing with monotonicity
pub use instantiated_eager_monotonicity::InstantiatedEagerMonotonicity;
pub use instantiated_lazy_monotonicity::InstantiatedLazyMonotonicity;
pub use quantified_aggregated_monotonicity::QuantifiedAggregatedMonotonicity;
pub use quantified_individual_monotonicity::QuantifiedIndividualMonotonicity;

pub use crate::smt_solver::utils::Monotonicity;

/// Z3 prints `WARNING: optimization with quantified constraints is not supported`
/// when `z3::Optimize` sees a quantified formula. The quantified monotonicity
/// encodings use quantifiers on purpose; the previous solver silenced the same warning.
pub(super) fn silence_quantified_optimization_warning() {
    z3::set_global_param("warning", "false");
}

/// A unifying trait implemented by all solver extensions that can be used to enforce
/// [`MonotonicityConstraint`]s.
pub trait MonotonicityExtension: SolverExtension {
    /// Register a new [`MonotonicityConstraint`] (for uninterpreted functions).
    ///
    /// Duplicate registration of the same polarity is ignored. Conflicting polarities on the
    /// same argument (e.g., `f` is both positively and negatively monotone in `i`) are rejected
    /// by the current implementations.
    ///
    /// Note that adding new constraints *after* some assertions have already been applied
    /// is not generally allowed because the extension may not be able to retroactively apply
    /// monotonicity to previous function applications. However, it is up to the extension
    /// implementation to explicitly enforce this rule.
    ///
    /// TODO: Potentially allow the conflicting monotonicity constraints to be registered.
    ///
    /// TODO: To be fair I am not sure what the argument type should actually be. Maybe MonotonicityConstraint
    ///       is well suited for this, maybe not, we'll see.
    fn register_monotonicity(&mut self, constraint: MonotonicityConstraint) -> anyhow::Result<()>;

    /// Registered monotonicity specifications for uninterpreted functions.
    /// Fully specified updates are currently not tracked here.
    fn monotonicity_registry(&self) -> &FunctionMonotonicityRegistry;
}

impl_downcast!(MonotonicityExtension);

pub type DynMonotonicityExtension = Box<dyn MonotonicityExtension>;

/// Closed set of monotonicity encoding options. Pass a variant to
/// [`build_monotonicity_extension`] to construct the matching extension.
///
/// Adding a fifth encoding is a compile error in [`build_monotonicity_extension`].
/// [`monotonicity_extension_from_solver`] must be updated to downcast the new type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MonotonicityEncoding {
    InstantiatedEager,
    InstantiatedLazy,
    QuantifiedIndividual,
    QuantifiedAggregated,
}

/// Build the concrete extension for given `encoding`.
///
/// `optimize_boolean_quantifiers` is only really used by [`MonotonicityEncoding::QuantifiedIndividual`].
pub fn build_monotonicity_extension(
    encoding: MonotonicityEncoding,
    optimize_boolean_quantifiers: bool,
) -> DynMonotonicityExtension {
    match encoding {
        MonotonicityEncoding::InstantiatedEager => {
            Box::new(InstantiatedEagerMonotonicity::default())
        }
        MonotonicityEncoding::InstantiatedLazy => Box::new(InstantiatedLazyMonotonicity::default()),
        MonotonicityEncoding::QuantifiedIndividual => {
            let mut extension = QuantifiedIndividualMonotonicity::default();
            extension.optimize_boolean_quantifiers = optimize_boolean_quantifiers;
            Box::new(extension)
        }
        MonotonicityEncoding::QuantifiedAggregated => {
            Box::new(QuantifiedAggregatedMonotonicity::default())
        }
    }
}

/// Downcast `ext` to [`MonotonicityExtension`] if it is one of the four encodings.
pub fn monotonicity_extension_from_solver(
    ext: &dyn SolverExtension,
) -> Option<&dyn MonotonicityExtension> {
    if let Some(e) = ext.downcast_ref::<InstantiatedEagerMonotonicity>() {
        return Some(e);
    }
    if let Some(e) = ext.downcast_ref::<InstantiatedLazyMonotonicity>() {
        return Some(e);
    }
    if let Some(e) = ext.downcast_ref::<QuantifiedIndividualMonotonicity>() {
        return Some(e);
    }
    if let Some(e) = ext.downcast_ref::<QuantifiedAggregatedMonotonicity>() {
        return Some(e);
    }
    None
}

#[cfg(test)]
pub(crate) mod test_setup;
