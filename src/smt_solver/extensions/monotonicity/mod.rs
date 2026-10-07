use crate::smt_solver::SolverExtension;
use downcast_rs::impl_downcast;

mod monotonicity_constraint;
mod quantified_aggregated_monotonicity;
mod quantified_individual_monotonicity;

pub use monotonicity_constraint::{FunctionMonotonicity, MonotonicityConstraint};
pub use quantified_aggregated_monotonicity::QuantifiedAggregatedMonotonicity;
pub use quantified_individual_monotonicity::QuantifiedIndividualMonotonicity;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Monotonicity {
    Positive,
    Negative,
}

/// A unifying trait implemented by all solver extensions that can be used to enforce
/// [`MonotonicityConstraint`]s.
pub trait MonotonicityExtension: SolverExtension {
    /// Register a new [`MonotonicityConstraint`].
    ///
    /// Duplicate registration should be ignored. Conflicting registrations (e.g., `f` is both
    /// positively and negatively monotone) are allowed, but are typically not useful in practice.
    ///
    /// Note that adding new constraints *after* some assertions have already been applied
    /// is not generally allowed because the extension may not be able to retroactively apply
    /// monotonicity to previous function applications. However, it is up to the extension
    /// implementation to explicitly enforce this rule.
    ///
    /// TODO: To be fair I am not sure what the argument type should actually be. Maybe MonotonicityConstraint
    ///       is well suited for this, maybe not, we'll see.
    fn register_monotonicity(&mut self, constraint: MonotonicityConstraint) -> anyhow::Result<()>;
}

impl_downcast!(MonotonicityExtension);

pub type DynMonotonicityExtension = Box<dyn MonotonicityExtension>;
