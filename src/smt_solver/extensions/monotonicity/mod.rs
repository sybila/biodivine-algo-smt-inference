use crate::smt_solver::{FunctionDataRegistry, SolverExtension};
use downcast_rs::impl_downcast;
use std::rc::Rc;

/// Motonicity lemma creation logic used by both eager and lazy instantiated monotonicity extensions.
mod lemma_generation;

mod instantiated_eager_monotonicity;
mod instantiated_lazy_monotonicity;
mod quantified_aggregated_monotonicity;
mod quantified_individual_monotonicity;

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

/// Marker trait of the solver extensions that enforce the monotone arguments of a
/// [`FunctionDataRegistry`] (one implementation per [`MonotonicityEncoding`]).
pub trait MonotonicityExtension: SolverExtension {}

impl_downcast!(MonotonicityExtension);

pub type DynMonotonicityExtension = Box<dyn MonotonicityExtension>;

/// Closed set of monotonicity encoding options. Pass a variant to
/// [`build_monotonicity_extension`] to construct the matching extension.
///
/// Adding a fifth encoding is a compile error in [`build_monotonicity_extension`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MonotonicityEncoding {
    InstantiatedEager,
    InstantiatedLazy,
    QuantifiedIndividual,
    QuantifiedAggregated,
}

/// Build the concrete extension for given `encoding`, enforcing the monotone arguments of
/// `function_data`.
///
/// `optimize_boolean_quantifiers` is only really used by [`MonotonicityEncoding::QuantifiedIndividual`].
pub fn build_monotonicity_extension(
    encoding: MonotonicityEncoding,
    function_data: Rc<FunctionDataRegistry>,
    optimize_boolean_quantifiers: bool,
) -> DynMonotonicityExtension {
    match encoding {
        MonotonicityEncoding::InstantiatedEager => {
            Box::new(InstantiatedEagerMonotonicity::new(function_data))
        }
        MonotonicityEncoding::InstantiatedLazy => {
            Box::new(InstantiatedLazyMonotonicity::new(function_data))
        }
        MonotonicityEncoding::QuantifiedIndividual => Box::new(
            QuantifiedIndividualMonotonicity::new(function_data, optimize_boolean_quantifiers),
        ),
        MonotonicityEncoding::QuantifiedAggregated => {
            Box::new(QuantifiedAggregatedMonotonicity::new(function_data))
        }
    }
}

#[cfg(test)]
pub(crate) mod test_setup;
