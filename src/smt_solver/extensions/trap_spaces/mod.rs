//! Solver extensions that enforce the subspace specifications ([`crate::smt_solver::FnSpec`]) of
//! a [`FunctionDataRegistry`], which trap-space constraints register. One implementation per
//! enforcement mode, built by [`build_trap_space_extension`].

use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use crate::smt_solver::{FunctionDataRegistry, SolverExtension};
use downcast_rs::impl_downcast;
use std::rc::Rc;

mod instantiated_eager_trap_spaces;
mod quantified_trap_spaces;

pub use instantiated_eager_trap_spaces::InstantiatedEagerTrapSpaces;
pub use quantified_trap_spaces::QuantifiedTrapSpaces;

/// Marker trait of the solver extensions that enforce the subspace specifications of a
/// [`FunctionDataRegistry`].
pub trait TrapSpaceExtension: SolverExtension {}

impl_downcast!(TrapSpaceExtension);

pub type DynTrapSpaceExtension = Box<dyn TrapSpaceExtension>;

/// Build the trap-space extension that matches the monotonicity `encoding` (the `--solver`
/// value), enforcing the subspace specifications of `function_data`.
///
/// Both quantified encodings get [`QuantifiedTrapSpaces`], the instantiated eager encoding gets
/// [`InstantiatedEagerTrapSpaces`].
///
/// # Panics
///
/// The instantiated lazy encoding is not implemented yet.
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
            unimplemented!("Trap spaces are not implemented for instantiated lazy encoding.")
        }
    }
}
