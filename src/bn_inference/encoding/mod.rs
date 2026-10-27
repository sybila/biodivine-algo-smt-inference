use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::{InferenceProblem, PerturbationValue};
use crate::smt_solver::DynSolverExtension;
use crate::smt_solver::utils::TypedAst;
use biodivine_lib_param_bn::VariableId;
use std::collections::BTreeMap;

/// Implementation of [`PerturbationEncoder`].
mod perturbation_encoder;
/// Implementation of [`ProblemEncoder`] responsible for decoding inferred SMT models.
mod problem_decoder;
/// Implementation of [`ProblemEncoder`] responsible for encoding an [`InferenceProblem`] into SMT.
mod problem_encoder;
mod sidecar;

pub(crate) use sidecar::SidecarQuery;

/// Encoding methods constraints use while building assertions.
///
/// [`ProblemEncoder`] implements the unperturbed ("wild type") encoding. A proxy implementor can
/// change the encoding.
/// For example, [`PerturbationEncoder`] does this for a permanent perturbation: clamped variables
/// evaluate to a constant.
pub trait Encoder {
    /// The [`InferenceProblem`] being encoded.
    fn problem(&self) -> &InferenceProblem;

    /// Atom for `variable` in a symbolic `state`.
    ///
    /// Usually a free constant. Observation propagation can replace it with a numeral.
    fn state_atom(&self, state: &str, variable: VariableId) -> &TypedAst;

    /// Metadata for the update function of `variable`.
    fn update_function(&self, variable: VariableId) -> &UpdateFunctionDefinition;

    /// Expression for the update function of `variable` applied to `args`.
    ///
    /// This follows that variable's update, and an implementor may replace it. A
    /// [`PerturbationEncoder`] returns a constant for each clamped variable.
    fn mk_update_function_call(&self, variable: VariableId, args: &[TypedAst]) -> TypedAst;
}

/// Result of [`ProblemEncoder::check_sidecars`].
enum SidecarChecks {
    /// Queued by [`ProblemEncoder::prepare`], including when there is nothing to run.
    /// [`ProblemEncoder::check_sidecars`] still has to be called.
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
/// It owns every SMT symbol of the problem: update functions, state atoms shared by all
/// perturbations, and inferred perturbation values. Its own [`Encoder`] implementation is the
/// unperturbed ("wild type") view. A [`PerturbationEncoder`] wraps it to provide the view of a
/// constraint asserted under a permanent perturbation.
///
/// Construct with [`ProblemEncoder::prepare`], then continue with
/// [`ProblemEncoder::check_sidecars`] and [`ProblemEncoder::into_solver`].
pub struct ProblemEncoder {
    /// Referencing the associated inference problem.
    pub problem: InferenceProblem,
    /// Update function definitions of model variables.
    update_functions: BTreeMap<VariableId, UpdateFunctionDefinition>,
    /// Assigns each declared state the literals necessary to construct the state.
    ///
    // TODO: Symbols that no asserted constraint references are unconstrained. This affects
    //  state atoms of a declared but unused state, and inferred perturbation values that no
    //  perturbed constraint reaches. Such a symbol gets no `Int` bounds (the bounded-int
    //  extension adds them only for asserted formulas), so it can decode to an out-of-domain
    //  value. When it is projected during enumeration, it also multiplies the solutions.
    //  Track which symbols the assertions reference, and skip the others in decoding and
    //  blocking.
    state_atoms: BTreeMap<String, BTreeMap<VariableId, TypedAst>>,
    /// Solver extensions configured during [`Self::prepare`]. Taken by [`Self::into_solver`].
    extensions: Option<Vec<DynSolverExtension>>,
    /// Sidecar checks queued by [`Self::prepare`]. [`Self::into_solver`] requires [`SidecarChecks::Passed`].
    sidecars: SidecarChecks,
    /// Assigns each declared perturbation one symbol per inferred value. The symbols must exist
    /// before the [`Solver`](crate::smt_solver::Solver) so their domains can be declared, and
    /// they must outlive every short-lived [`PerturbationEncoder`] that references them.
    perturbation_symbols: BTreeMap<String, BTreeMap<VariableId, TypedAst>>,
}

/// A wrapper around [`ProblemEncoder`] that overrides the update functions of certain variables
/// with a value, implementing a permanent perturbation (over-expression or knockout).
///
/// A fixed value becomes a constant. An inferred value becomes a symbol owned by the
/// [`ProblemEncoder`] and shared by all constraints under the same perturbation. Symbolic states
/// are shared with the wild type, so the perturbation only changes calls to an update function.
/// Unclamped variables fall back to the wild-type update.
/// Regulation perturbations are not supported.
///
/// Construct with [`ProblemEncoder::perturbation_encoder`].
pub struct PerturbationEncoder<'a> {
    wild_type: &'a ProblemEncoder,
    values: &'a BTreeMap<VariableId, PerturbationValue>,
    symbols: &'a BTreeMap<VariableId, TypedAst>,
}
