use crate::smt_solver::SolverExtension;
use downcast_rs::impl_downcast;

mod function_monotonicity_registry;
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

/// A unifying trait implemented by all solver extensions that can be used to enforce
/// [`MonotonicityConstraint`]s.
pub trait MonotonicityExtension: SolverExtension {
    /// Register a new [`MonotonicityConstraint`].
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
    fn monotonicity_registry(&self) -> &FunctionMonotonicityRegistry;
}

impl_downcast!(MonotonicityExtension);

pub type DynMonotonicityExtension = Box<dyn MonotonicityExtension>;

#[cfg(test)]
pub(crate) mod test_setup;
