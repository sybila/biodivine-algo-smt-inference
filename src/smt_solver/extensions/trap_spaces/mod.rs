//! Solver extensions that enforce the subspace specifications ([`crate::smt_solver::FnSpec`]) of
//! a [`FunctionDataRegistry`]. These specifications can be either generated from trap space
//! constraints or directly declared as update function's output on declared cubes.
//! One implementation per enforcement mode, built by [`build_trap_space_extension`].

use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use crate::smt_solver::{FunctionDataRegistry, SolverExtension};
use downcast_rs::impl_downcast;
use std::rc::Rc;

mod instantiated_eager_trap_spaces;
mod instantiated_lazy_trap_spaces;
mod quantified_trap_spaces;
#[cfg(test)]
mod test_setup;

pub use instantiated_eager_trap_spaces::InstantiatedEagerTrapSpaces;
pub use instantiated_lazy_trap_spaces::InstantiatedLazyTrapSpaces;
pub use quantified_trap_spaces::QuantifiedTrapSpaces;

/// Marker trait of the solver extensions that enforce the subspace specifications of a
/// [`FunctionDataRegistry`].
pub trait TrapSpaceExtension: SolverExtension {}

impl_downcast!(TrapSpaceExtension);

pub type DynTrapSpaceExtension = Box<dyn TrapSpaceExtension>;

/// Build the trap-space extension that matches the monotonicity `encoding` (the `--solver`
/// value), enforcing the subspace specifications of `function_data`.
///
/// Both quantified encodings get [`QuantifiedTrapSpaces`], the instantiated ones
/// [`InstantiatedEagerTrapSpaces`] and [`InstantiatedLazyTrapSpaces`].
pub fn build_trap_space_extension(
    encoding: MonotonicityEncoding,
    function_data: Rc<FunctionDataRegistry>,
) -> DynTrapSpaceExtension {
    match encoding {
        MonotonicityEncoding::QuantifiedIndividual | MonotonicityEncoding::QuantifiedAggregated => {
            Box::new(QuantifiedTrapSpaces::new(function_data))
        }
        MonotonicityEncoding::InstantiatedEager => {
            Box::new(InstantiatedEagerTrapSpaces::new(function_data))
        }
        MonotonicityEncoding::InstantiatedLazy => {
            Box::new(InstantiatedLazyTrapSpaces::new(function_data))
        }
    }
}
