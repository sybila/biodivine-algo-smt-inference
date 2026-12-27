use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::{InferenceProblem, PerturbationEntry, PerturbedElement};
use crate::smt_solver::utils::{Monotonicity, TypedAst};
use crate::smt_solver::{DynSolverExtension, FnSpec, FunctionDataRegistry};
use biodivine_lib_param_bn::VariableId;
use std::collections::BTreeMap;
use std::rc::Rc;
use z3::ast::Bool;

/// Implementation of [`ProblemEncoder`] responsible for biasing the solver towards `*` in spaces.
mod bias_subspaces_to_any;
/// Implementation of [`FreshStatesEncoder`].
mod fresh_states_encoder;
/// Implementation of [`ProblemEncoder`] responsible for inlining values fixed by observations.
mod observation_propagation;
/// Implementation of [`PerturbationEncoder`].
mod perturbation_encoder;
/// Implementation of [`ProblemEncoder`] responsible for decoding inferred SMT models.
mod problem_decoder;
/// Implementation of [`ProblemEncoder`] responsible for encoding an [`InferenceProblem`] into SMT.
mod problem_encoder;
/// Implementation of [`ProblemEncoder`] responsible for enumeration encoding.
mod problem_enumeration;
mod sidecar;

pub(crate) use sidecar::SidecarQuery;

/// The default largest number of non-monotone arguments of a fully specified update function
/// for which its subspace specification is expanded into a quantifier-free formula (`2^k`
/// extreme-point inputs for `k` non-monotone arguments; monotone arguments only need their
/// extreme points, see [`crate::smt_solver::FnSpec::mk_expanded_monotone_with`]). With no
/// declared monotone arguments this equals the function's arity. Functions with more
/// non-monotone arguments keep a quantified specification, which Z3 may fail to decide
/// (`UNKNOWN`) when the space bounds are symbolic.
pub const DEFAULT_MAX_SPEC_EXPANSION_ARITY: usize = 16;

/// Encoding methods constraints use while building assertions.
///
/// [`ProblemEncoder`] implements the unperturbed ("wild type") encoding. A proxy implementor
/// can change the encoding. For example, [`PerturbationEncoder`] applies a perturbation to the
/// update function calls and specifications. [`FreshStatesEncoder`] adds symbolic states over
/// fresh atoms on top of any encoder.
pub trait Encoder {
    /// The [`InferenceProblem`] being encoded.
    fn problem(&self) -> &InferenceProblem;

    /// Atom for `variable` in a symbolic `state`.
    ///
    /// Usually a free constant. Observation propagation can replace it with a numeral, or an
    /// equivalent expression. For example, the `high` bound of a variable in space can be
    /// replaced with its `low` bound if they should be equal.
    fn state_atom(&self, state: &str, variable: VariableId) -> &TypedAst;

    /// Metadata for the update function of `variable`.
    fn update_function(&self, variable: VariableId) -> &UpdateFunctionDefinition;

    /// Expression for the update function of `variable` applied to `args`, in this encoding:
    /// for example, an application of the uninterpreted function or the inlined update
    /// expression, possibly with perturbed arguments or a replaced output (see the implementors).
    fn mk_update_function_call(&self, variable: VariableId, args: &[TypedAst]) -> TypedAst;

    /// The declared monotone arguments of the update function of `variable`, by argument index.
    ///
    /// For a prepared [`ProblemEncoder`], an uninterpreted function returns `Some` (possibly
    /// empty) from [`crate::smt_solver::FunctionData::monotone_arguments`], and a fully specified function returns
    /// `Some` only when it has declared `RegulatorIsMonotone` constraints (verified by the
    /// sidecar queries). `None` when no information is available. Monotonicity is preserved by
    /// perturbations (fixing an argument or replacing the output with a constant keeps the
    /// function monotone).
    fn update_function_monotone_arguments(
        &self,
        _variable: VariableId,
    ) -> Option<&BTreeMap<usize, Monotonicity>> {
        None
    }

    /// How the specification `spec` of the update function of `variable` applies in this
    /// encoding (the counterpart of [`Self::mk_update_function_call`]): a specification for a
    /// solver extension and / or a formula without function symbols, which together hold
    /// exactly if `spec` holds in this encoding. Assumes a non-empty specification subspace.
    ///
    /// For example:
    /// - a specification of a wild-type uninterpreted function stays as is;
    /// - a fully specified wild-type function gives a formula;
    /// - a perturbation can change the bounds or replace the specification (see the
    ///   implementors).
    ///
    /// # Panics
    ///
    /// Bounds must be `Bool`.
    fn encode_update_function_spec(&self, variable: VariableId, spec: FnSpec)
    -> UpdateFunctionSpec;
}

/// How a specification of an update function applies in an encoding (see
/// [`Encoder::encode_update_function_spec`]): a specification left for a solver extension, a
/// formula without function symbols asserted directly, or both (e.g., used for a candidate
/// output perturbation). Together, they hold exactly if the original specification holds.
#[derive(Clone, Debug)]
pub struct UpdateFunctionSpec {
    /// A specification of the uninterpreted update function, to be enforced by a solver
    /// extension.
    pub specification: Option<FnSpec>,
    /// A formula without function symbols, asserted directly to the solver.
    pub formula: Option<Bool>,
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
/// It owns every SMT declaration of the problem: update functions, state atoms shared by all
/// perturbations, inferred perturbation atoms, and candidate selector constants. Its own
/// [`Encoder`] implementation is the unperturbed ("wild type") view. A [`PerturbationEncoder`]
/// wraps it to provide the view of a constraint asserted under a permanent perturbation.
///
/// Construct with [`ProblemEncoder::prepare`], then continue with
/// [`ProblemEncoder::check_sidecars`] and [`ProblemEncoder::into_solver`].
pub struct ProblemEncoder {
    /// Referencing the associated inference problem.
    pub problem: InferenceProblem,
    /// Update function definitions of model variables.
    update_functions: BTreeMap<VariableId, UpdateFunctionDefinition>,
    /// Domains, monotone arguments, and specifications of the uninterpreted update functions,
    /// shared with the extensions. Complete after [`Self::prepare`].
    ///
    /// This aggregates information that is needed to set up the SMT solver extensions as well as
    /// for the decoding of the model.
    function_data: Rc<FunctionDataRegistry>,
    /// Assigns each declared state the literals necessary to construct the state.
    ///
    // Note: Atoms that no assertion references (e.g., all atoms of a declared but unused state,
    //  or a variable that no constraint mentions in some state) are unconstrained. They decode
    //  to Z3's default value (`0` / `false`), which lies in the domain since all domains start
    //  at `0`. Projecting onto them enumerates all their values, still within the domain: once
    //  a blocking clause mentions an atom, the bounded-int extension bounds the value to the domain.
    state_atoms: BTreeMap<String, BTreeMap<VariableId, TypedAst>>,
    /// Solver extensions configured during [`Self::prepare`]. Taken by [`Self::into_solver`].
    extensions: Option<Vec<DynSolverExtension>>,
    /// Sidecar checks queued by [`Self::prepare`]. [`Self::into_solver`] requires [`SidecarChecks::Passed`].
    sidecars: SidecarChecks,
    /// SMT symbols for each perturbed element, per declared perturbation ([`PerturbationSymbol`] has
    /// the inferred-value atom and optional candidate selector).
    /// These must exist before the `Solver` so their domains can be declared, and they must outlive
    /// every short-lived [`PerturbationEncoder`] that references them.
    perturbation_symbols: BTreeMap<String, BTreeMap<PerturbedElement, PerturbationSymbol>>,
    /// Largest number of non-monotone arguments of a fully specified update function whose
    /// specification is expanded into a quantifier-free formula instead of a quantified one.
    max_spec_expansion_arity: usize,
    /// Monotone arguments of fully specified update functions, as declared by
    /// `RegulatorIsMonotone` constraints and verified by the sidecar checks. Uninterpreted
    /// functions use [`FunctionData::monotone_arguments`] instead. Complete after
    /// [`Self::prepare`].
    fully_specified_monotone_arguments: BTreeMap<VariableId, BTreeMap<usize, Monotonicity>>,
}

/// SMT constants of one element (variable or regulation) listed under a perturbation.
///
/// An element that must be fixed to a constant has no entry.
pub(crate) struct PerturbationSymbol {
    /// Free SMT constant (atom) for the inferred clamp (`?`). `None` when the clamp is a fixed numeral.
    atom: Option<TypedAst>,
    /// Boolean constant that is true when this candidate is perturbed. `None` when the variable
    /// must be perturbed (no selector needed).
    selector: Option<Bool>,
}

/// A wrapper around [`ProblemEncoder`] that overrides the update functions of certain variables
/// with a value, implementing a permanent perturbation (over-expression or knockout), and
/// replaces regulator arguments of certain update functions with a value (regulation
/// perturbation, e.g., an edge knockout).
///
/// A fixed value becomes a constant. A symbolic value (`?`) becomes a free SMT symbol (atom)
/// owned by the [`ProblemEncoder`] and shared by all constraints under the same perturbation.
///
/// A candidate perturbation entry becomes `ite(selector, value, wild-type update)`, where the
/// selector is a Boolean constant also owned by the [`ProblemEncoder`]. Symbolic states are shared
/// with the wild type, so the perturbation only changes calls to an update function and
/// specifications of update functions (see `encode_update_function_spec`).
///
/// A perturbed regulation `r -> t` replaces the `r` argument of every `f_t` call with the
/// value (or `ite(selector, value, argument)` for a candidate) before the call is built. Other
/// readers of `r` are unchanged.
///
/// Construct with [`ProblemEncoder::perturbation_encoder`].
pub struct PerturbationEncoder<'a> {
    wild_type: &'a ProblemEncoder,
    entries: &'a BTreeMap<PerturbedElement, PerturbationEntry>,
    symbols: &'a BTreeMap<PerturbedElement, PerturbationSymbol>,
    /// Perturbed regulations grouped by target: the regulator's argument index in the
    /// target's update function, the element, and its entry.
    /// This lookup table makes `perturb_arguments` cheap.
    regulations: BTreeMap<VariableId, Vec<(usize, PerturbedElement, &'a PerturbationEntry)>>,
}

/// An [`Encoder`] that adds named symbolic states that the problem does not declare, each over
/// fresh atoms, and delegates everything else (including the problem's states and the possibly
/// perturbed update calls) to an inner encoder.
///
/// This builds formulas over quantified states with the usual state constraints, such as
/// `StateIsFixedPoint` and `ValueComparison`, e.g. CEGAR templates whose counterexample is made
/// of states: one state for `AllFixedPoints`; later, a `low` / `high` pair for a trap space, or
/// a sequence of states for a trajectory. Such formulas are only templates: the fresh atoms do
/// not become states of the problem, so they never show up in decoding, printing, or
/// projections.
pub struct FreshStatesEncoder<'a> {
    inner: &'a dyn Encoder,
    /// The fresh states with their atoms, per variable.
    states: BTreeMap<String, BTreeMap<VariableId, TypedAst>>,
}
