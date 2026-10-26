use crate::bn_inference::InferenceProblem;
use crate::bn_inference::UpdateFunctionDefinition;
use crate::smt_solver::DynSolverExtension;
use crate::smt_solver::utils::TypedAst;
use biodivine_lib_param_bn::VariableId;
use std::collections::BTreeMap;

mod decode;
mod encode;
mod sidecar;
pub(crate) use sidecar::SidecarQuery;

/// Result of [`InferenceProblemEncoder::check_sidecars`].
enum SidecarChecks {
    /// Queued by [`InferenceProblemEncoder::prepare`], including when there is nothing to run.
    /// [`InferenceProblemEncoder::check_sidecars`] still has to be called.
    Pending(Vec<SidecarQuery>),
    /// Every queued query held.
    Passed,
    /// At least one queued query did not hold.
    Failed,
}

/// A static collection of SMT formulas and declarations that are collectively used to
/// actually encode an [`InferenceProblem`] into a solver query. Subsequently, this object
/// is also used to translate the elements of the resulting model back into an interpretable
/// result.
///
/// Construct with [`InferenceProblemEncoder::prepare`], then
/// [`InferenceProblemEncoder::check_sidecars`] and [`InferenceProblemEncoder::into_solver`].
pub struct InferenceProblemEncoder {
    /// Referencing the associated inference problem.
    pub problem: InferenceProblem,
    /// Update function definitions of model variables.
    update_functions: BTreeMap<VariableId, UpdateFunctionDefinition>,
    /// Assigns each declared state the literals necessary to construct the state.
    state_atoms: BTreeMap<String, BTreeMap<VariableId, TypedAst>>,
    /// Solver extensions configured during [`Self::prepare`]. Taken by [`Self::into_solver`].
    extensions: Option<Vec<DynSolverExtension>>,
    /// Sidecar checks queued by [`Self::prepare`]. [`Self::into_solver`] requires [`SidecarChecks::Passed`].
    sidecars: SidecarChecks,
}
