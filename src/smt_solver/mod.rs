pub mod extensions;
pub mod utils;

mod fn_spec;
mod function_data_registry;
mod quiet_segment;
mod soft_constraint_strategy;
mod solver;
mod solver_extension;

// Re-export all relevant types out of the private implementation-specific modules.

pub use fn_spec::{DEFAULT_CNF_EXPANSION_CUTOFF, FnSpec, MonotoneFnSpec};
pub use function_data_registry::{FunctionData, FunctionDataRegistry};
pub use quiet_segment::QuietSegment;
pub use soft_constraint_strategy::SoftConstraintStrategy;
pub use solver::Solver;
pub use solver_extension::DynEnumerationExtension;
pub use solver_extension::DynSolverExtension;
pub use solver_extension::EnumerationExtension;
pub use solver_extension::SolverExtension;
pub use utils::{AstType, CmpOp, IntAtom, IntFunction, Monotonicity, TypedAst};
