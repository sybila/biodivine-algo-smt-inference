//! Enumeration of *maximal* and *minimal* trap spaces across all networks satisfying an
//! inference problem.
//!
//! The candidate trap space `M` is a **declared symbolic space** of the [`InferenceProblem`]: it is
//! declared with [`InferenceProblem::declare_space`] (or `space : declare : M` in a `.aeon`
//! model), and the problem may impose arbitrary constraints on it, for example the space position
//! relations `M ⊆ target` or `M ∩ avoid = ∅` of
//! [`crate::bn_inference::constraints::SpaceRelation`], or variable bindings (`#M/v` comparisons,
//! [`crate::bn_inference::constraints::VariableInSpaceBinding`]). Let `C` be all hard constraints
//! of the problem.
//!
//! Given a declared space `M`, a network context (the wild type by default, or the network under
//! a selected named concrete fixed perturbation; see
//! [`ExtremalTrapSpacesOptions::perturbation`]), and an [`TrapSpaceExtremum`],
//! [`enumerate_extremal_trap_spaces`] returns
//!
//! ```text
//! { T | ∃ N ∈ N(P): T is a trap space of N in the selected context,
//!                  T satisfies C,
//!                  and no U with T ⊊ U (maximal) resp. U ⊊ T (minimal),
//!                  U a trap space of N in that context and U satisfies C }.
//! ```
//!
//! That is, the union over all valid networks of the inclusion-maximal (resp. inclusion-minimal)
//! elements of the set of constraint-satisfying trap spaces of the network (semantics A).
//! Extremality is assessed *among the constraint-satisfying trap spaces*: a larger (resp.
//! smaller) trap space of the network that violates a user constraint does not hide a smaller
//! (resp. larger) trap space that satisfies it. Each distinct space is reported once. The
//! convenience wrappers [`enumerate_maximal_trap_spaces`] and
//! [`enumerate_minimal_trap_spaces`] (and their streaming `for_each_*` counterparts) fix the
//! extremum; [`enumerate_extremal_trap_spaces`] / [`for_each_extremal_trap_space`] take it from the options.
//!
//! # Algorithm
//!
//! The enumerator declares no hidden space and adds no target or subspace bindings to `M`: it
//! validates that `M` is declared, adds `SpaceIsTrapSpace(M)` in the selected network context (as
//! an ordinary wild-type constraint by default, or under the selected perturbation via
//! [`InferenceProblem::assert_perturbed_constraint`], so that trapness uses the
//! [`crate::bn_inference::PerturbationEncoder`] with perturbed regulator arguments and perturbed
//! variable outputs), and keeps all user constraints on `M` as ordinary constraints. Candidates
//! are then enumerated by a bound `k` on the total number of variables that `M` fixes, from the
//! extreme end towards the other: increasing `k = 0, 1, ..., number of variables` for maximal
//! trap spaces (fewest fixed variables first), decreasing `k = number of variables, ..., 0` for
//! minimal trap spaces (most fixed variables first):
//!
//! 1. Solve under the temporary assumption "at most `k` variables are fixed by `M`" (maximal) or
//!    "at least `k` variables are fixed by `M`" (minimal; see
//!    [`crate::smt_solver::Solver::check_with_assumptions`]). The universal space fixes no
//!    variable, so it is handled at level `k = 0` for maximal enumeration; a singleton fixes
//!    every variable, so it is handled at level `k = number of variables` for minimal
//!    enumeration. The vacuous bound (`k = number of variables` for maximal, `k = 0` for
//!    minimal) is omitted.
//! 2. After finding a concrete space `M = X`, add the permanent blocking formula
//!
//!    ```text
//!    maximal: M != X  ∧  (¬TrapSpace(X) ∨ ¬(M ⊆ X)).
//!    minimal: M != X  ∧  (¬TrapSpace(X) ∨ ¬(X ⊆ M)).
//!    ```
//!
//!    `M != X` reports each distinct space once. The second conjunct excludes subspaces
//!    (maximal) resp. superspaces (minimal) of a larger (resp. smaller) trap space of the same
//!    network that satisfies the user constraints (because any reported `X` satisfies `C`),
//!    while leaving the same `M` available for another network or constraint set in which `X`
//!    is not a trap space. `¬TrapSpace(X)` is quantifier-free (see
//!    [`mk_not_trap_space_formula`]) and is built with the encoder of the selected context, so
//!    its witness update-function calls also go through the
//!    [`crate::bn_inference::PerturbationEncoder`] under a perturbation.
//! 3. An UNSAT level only finishes the current bound: the loop continues with the next `k`.
//!
//! A strict superspace fixes strictly fewer variables and a strict subspace strictly more, so
//! the soundness/completeness argument carries over to arbitrary constraints `C` in both
//! directions: an extremal constraint-satisfying trap space `T` of a valid network satisfies
//! the level assumption at `k = fixed(T)`, and a previously added blocker can only exclude `T`
//! through a reported constraint-satisfying trap space `X` of the same network with `T ⊊ X`
//! (maximal) resp. `X ⊊ T` (minimal), contradicting the extremality of `T`.
//!
//! Use [`for_each_extremal_trap_space`] for a streaming callback API and
//! [`ExtremalTrapSpacesOptions::max_solutions`] to limit the number of reported spaces.
//!
//! Minimal enumeration is the exact dual of maximal enumeration: the same validation, solver
//! setup, `¬TrapSpace(X)` formula and level loop, with the level bound, level order and blocker
//! direction reversed. Nothing else differs, so both extrema share this one implementation.
//!
//! # Scope
//!
//! Boolean models with hard constraints. Trap spaces are evaluated for the wild-type network by
//! default (`perturbation: None`), even when the inference problem declares perturbations. A
//! selected perturbation must be concrete fixed: every entry is applied unconditionally (`must`)
//! with a fixed constant value. Inferred (`?`) values and candidate (`may`) entries are rejected
//! with an error pointing to issue
//! <https://github.com/sybila/biodivine-algo-smt-inference/issues/18>. Problems with any soft
//! constraint (including a soft `all_fixed_points` property) are rejected, and non-Boolean models
//! are rejected by the existing space validation.
//!
//! # Why not a solver extension?
//!
//! The level loop and blocking clauses superficially resemble an enumeration / CEGAR extension,
//! but the driver deliberately stays outside the `SolverExtension` architecture:
//!
//! - A `SolverExtension` reacts to assertions and to each model inside one solver check. Here
//!   the outer loop must change the temporary level assumption ("at most / at least `k`
//!   variables of `M` are fixed") between checks, and an UNSAT result under one assumption only
//!   ends that level; the extension callbacks have no access to the check's assumptions or to
//!   that loop control.
//! - The conditional blocker is not a projection block of a decoded solution. It relates the
//!   declared space `M` to the found space `X` and is conditional on a property of the current
//!   network (`TrapSpace(X)`). `ProjectionEnumeration`, which blocks all future models agreeing
//!   on a fixed projection, cannot express this, and the blocker cannot become a static lemma
//!   because the same `M` must remain available for a different witness network.
//! - The automatic `SpaceIsTrapSpace(M)` constraint is added before `ProblemEncoder::prepare`, so
//!   all existing encoders and extensions (monotonicity, trap spaces, CEGAR properties) handle it
//!   as an ordinary constraint. The driver reports spaces, not decoded inference solutions, and
//!   only uses each model to read `M`.
//!
//! In short, this is ordered enumeration driven by temporary assumptions and custom conditional
//! blockers, not CEGAR refinement of the encoded network theory. The only CEGAR involved is the
//! existing `all_fixed_points` extension, which runs unchanged inside the solver.

use crate::bn_inference::constraints::{SpaceIsTrapSpace, SpaceRelationKind, space_bounds};
use crate::bn_inference::{
    DEFAULT_MAX_SPEC_EXPANSION_ARITY, Encoder, InferenceProblem, PerturbationMode,
    PerturbationValue, ProblemEncoder, SpaceValue,
};
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use crate::smt_solver::extensions::trap_spaces::{
    InstantiatedEagerTrapSpaces, InstantiatedLazyTrapSpaces,
};
use crate::smt_solver::utils::{boolean_box_extremes, is_monotone_argument};
use crate::smt_solver::{DEFAULT_CNF_EXPANSION_CUTOFF, SoftConstraintStrategy, Solver};
use anyhow::bail;
use biodivine_lib_param_bn::VariableId;
use log::info;
use std::collections::BTreeMap;
use std::time::Instant;
use z3::Model;
use z3::ast::Bool;

/// Which end of the inclusion order trap space enumeration reports: the inclusion-maximal
/// (largest, fewest fixed variables) or inclusion-minimal (smallest, most fixed variables)
/// constraint-satisfying trap spaces. See the module documentation for the dual algorithms.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TrapSpaceExtremum {
    /// Inclusion-maximal trap spaces (fewest fixed variables). This is the default.
    #[default]
    Maximal,
    /// Inclusion-minimal trap spaces (most fixed variables).
    Minimal,
}

impl TrapSpaceExtremum {
    /// `"maximal"` or `"minimal"`, for log and error messages.
    pub fn label(self) -> &'static str {
        match self {
            TrapSpaceExtremum::Maximal => "maximal",
            TrapSpaceExtremum::Minimal => "minimal",
        }
    }

    /// Whether this extremum is [`TrapSpaceExtremum::Maximal`].
    pub fn is_maximal(self) -> bool {
        matches!(self, TrapSpaceExtremum::Maximal)
    }
}

/// Settings of [`enumerate_extremal_trap_spaces`].
#[derive(Clone, Debug)]
pub struct ExtremalTrapSpacesOptions {
    /// Whether to report maximal or minimal trap spaces (see [`TrapSpaceExtremum`]).
    /// The `enumerate_maximal_trap_spaces` / `enumerate_minimal_trap_spaces` wrappers override
    /// this field, so callers of those wrappers need not set it.
    pub extremum: TrapSpaceExtremum,
    /// The monotonicity / trap-space encoding used to build the solver (see
    /// [`MonotonicityEncoding`]).
    pub encoding: MonotonicityEncoding,
    /// Forwarded to [`ProblemEncoder::prepare`]: inline observations fixed by constraints.
    pub propagate_observations: bool,
    /// Forwarded to [`ProblemEncoder::prepare`]: simplify Boolean universal quantifiers.
    pub optimize_boolean_quantifiers: bool,
    /// Forwarded to [`ProblemEncoder::prepare`]: the largest number of non-monotone arguments
    /// of a fully specified update function whose specification is expanded into a
    /// quantifier-free formula. With no declared monotone arguments this is its arity. Functions
    /// with more non-monotone arguments keep a quantified specification, which Z3 may fail to
    /// decide when the space bounds are symbolic.
    pub max_spec_expansion_arity: usize,
    /// The maximum number of spaces to report (`None` means no limit). Enumeration stops as soon
    /// as this many spaces were reported.
    pub max_solutions: Option<usize>,
    /// Named perturbation whose perturbed network is used to evaluate trap spaces. `None`
    /// (the default) uses the wild-type network. The perturbation must be declared in the
    /// inference problem and consist only of `must` entries with fixed constant values.
    pub perturbation: Option<String>,
    /// Maximum number of non-monotonic `*` regulators for which `¬TrapSpace(X)` enumerates the
    /// box's input points concretely instead of introducing a fresh witness constant. Monotonic
    /// regulators take only their worst-case extreme value. Larger expanded boxes keep the
    /// compact fresh-witness encoding. The default is 5 (`2^5 = 32` points per function).
    pub witness_expansion_cutoff: usize,
    /// Prefer `*` for space values that are not directly specified (a heuristic; see
    /// [`ProblemEncoder::bias_subspaces_to_any`]).
    pub bias_subspaces_to_any: bool,
    /// Forwarded to `InstantiatedLazyTrapSpaces::set_defer_consistency_lemmas`.
    pub defer_lazy_consistency_lemmas: bool,
    /// Forwarded to the trap-space extensions' `set_cnf_expansion_cutoff`.
    pub cnf_expansion_cutoff: u64,
}

impl Default for ExtremalTrapSpacesOptions {
    fn default() -> Self {
        ExtremalTrapSpacesOptions {
            extremum: TrapSpaceExtremum::Maximal,
            encoding: MonotonicityEncoding::InstantiatedEager,
            propagate_observations: true,
            optimize_boolean_quantifiers: true,
            max_spec_expansion_arity: DEFAULT_MAX_SPEC_EXPANSION_ARITY,
            max_solutions: None,
            perturbation: None,
            witness_expansion_cutoff: DEFAULT_WITNESS_EXPANSION_CUTOFF,
            bias_subspaces_to_any: true,
            defer_lazy_consistency_lemmas: true,
            cnf_expansion_cutoff: DEFAULT_CNF_EXPANSION_CUTOFF,
        }
    }
}

/// Backwards-compatible alias for [`ExtremalTrapSpacesOptions`]. Prefer the new name; the
/// default extremum is [`TrapSpaceExtremum::Maximal`], and
/// [`enumerate_maximal_trap_spaces`] / [`for_each_maximal_trap_space`] force it regardless.
pub type MaximalTrapSpacesOptions = ExtremalTrapSpacesOptions;

/// Alias for [`ExtremalTrapSpacesOptions`] for callers that enumerate minimal trap spaces
/// directly through [`enumerate_extremal_trap_spaces`] / [`for_each_extremal_trap_space`]. The default extremum
/// is still [`TrapSpaceExtremum::Maximal`]; set `extremum: TrapSpaceExtremum::Minimal` (or use
/// [`enumerate_minimal_trap_spaces`], which forces it).
pub type MinimalTrapSpacesOptions = ExtremalTrapSpacesOptions;

/// A copy of `options` with the extremum forced to `extremum`, for the extremum-specific
/// wrappers. The wrappers take `&ExtremalTrapSpacesOptions` so existing call sites keep
/// compiling; forcing here makes the wrapper's contract hold even if the caller set the other
/// extremum in the options.
fn with_extremum(
    options: &ExtremalTrapSpacesOptions,
    extremum: TrapSpaceExtremum,
) -> ExtremalTrapSpacesOptions {
    let mut options = options.clone();
    options.extremum = extremum;
    options
}

/// Enumerate all trap spaces of the declared space `space` over all networks satisfying
/// `problem`, reporting the extremum selected by `options.extremum` (maximal by default).
///
/// `space` names a space declared in `problem` ([`InferenceProblem::declare_space`], or
/// `space : declare : <name>` in a `.aeon` model). Every hard constraint of the problem is kept,
/// including user constraints on that space such as `M ⊆ target` or `M ∩ avoid = ∅`; the
/// enumerator only adds the trap-space requirement for `space` in the selected network context
/// (see [`ExtremalTrapSpacesOptions::perturbation`]).
///
/// The result contains one assignment (a space over the problem's variables) for each distinct
/// space, in discovery order; the order is not significant. A space `T` is reported when some
/// valid network makes `T` a trap space satisfying the problem's constraints, and no strict
/// superspace `U` of `T` (maximal) resp. strict subspace `U` of `T` (minimal) is a trap space
/// of the same network satisfying those constraints (semantics A: extremality is assessed
/// among the constraint-satisfying trap spaces). If the inference problem has no valid network,
/// or the constraints on `space` are unsatisfiable, the result is empty.
///
/// This is a convenience wrapper around [`for_each_extremal_trap_space`]; `options.max_solutions`
/// limits the length of the returned vector.
///
/// The method treats every inference constraint as hard and supports Boolean models only. Trap
/// spaces are evaluated for the wild-type network by default, or for the network under the
/// selected named perturbation when [`ExtremalTrapSpacesOptions::perturbation`] is set; a
/// perturbation must be declared in the problem and consist only of `must` entries with fixed
/// constant values (inferred values and candidates are rejected; see issue
/// <https://github.com/sybila/biodivine-algo-smt-inference/issues/18>). An [`Err`] is returned
/// when the problem, the selected space, or the selected perturbation are invalid or unsupported,
/// or when the underlying solver / encoder fails.
pub fn enumerate_extremal_trap_spaces(
    problem: InferenceProblem,
    space: &str,
    options: &ExtremalTrapSpacesOptions,
) -> Result<Vec<BTreeMap<VariableId, SpaceValue>>, anyhow::Error> {
    let mut results = Vec::new();
    for_each_extremal_trap_space(problem, space, options, |found| {
        results.push(found.clone());
        Ok(())
    })?;
    Ok(results)
}

/// Enumerate all maximal trap spaces of the declared space `space` over all networks satisfying
/// `problem`. See [`enumerate_extremal_trap_spaces`] for the semantics; `options.extremum` is forced to
/// [`TrapSpaceExtremum::Maximal`].
pub fn enumerate_maximal_trap_spaces(
    problem: InferenceProblem,
    space: &str,
    options: &ExtremalTrapSpacesOptions,
) -> Result<Vec<BTreeMap<VariableId, SpaceValue>>, anyhow::Error> {
    enumerate_extremal_trap_spaces(
        problem,
        space,
        &with_extremum(options, TrapSpaceExtremum::Maximal),
    )
}

/// Enumerate all minimal trap spaces of the declared space `space` over all networks satisfying
/// `problem`. See [`enumerate_extremal_trap_spaces`] for the semantics; `options.extremum` is forced to
/// [`TrapSpaceExtremum::Minimal`].
pub fn enumerate_minimal_trap_spaces(
    problem: InferenceProblem,
    space: &str,
    options: &ExtremalTrapSpacesOptions,
) -> Result<Vec<BTreeMap<VariableId, SpaceValue>>, anyhow::Error> {
    enumerate_extremal_trap_spaces(
        problem,
        space,
        &with_extremum(options, TrapSpaceExtremum::Minimal),
    )
}

/// Enumerate all trap spaces of the declared space `space` over all networks satisfying
/// `problem`, streaming each distinct space to `callback` as soon as it is found, reporting the
/// extremum selected by `options.extremum` (maximal by default).
///
/// The declared space, its user constraints and the semantics are described in
/// [`enumerate_extremal_trap_spaces`]. `callback` is called once per distinct space in discovery order.
/// If it returns an error, the enumeration stops and that error is returned. The return value is
/// the number of spaces reported. `options.max_solutions` stops the enumeration early as soon as
/// that many spaces have been reported.
///
/// Validation, the supported problems, and the perturbation context are the same as for
/// [`enumerate_extremal_trap_spaces`]: Boolean hard-constraint problems only, wild type by default
/// (`perturbation: None`), and a selected perturbation must be concrete fixed (`must` with fixed
/// constant values), with inferred values and candidates rejected (see
/// [`ExtremalTrapSpacesOptions::perturbation`] and issue
/// <https://github.com/sybila/biodivine-algo-smt-inference/issues/18>).
pub fn for_each_extremal_trap_space<F>(
    mut problem: InferenceProblem,
    space: &str,
    options: &ExtremalTrapSpacesOptions,
    mut callback: F,
) -> Result<usize, anyhow::Error>
where
    F: FnMut(&BTreeMap<VariableId, SpaceValue>) -> anyhow::Result<()>,
{
    let variables = validate_problem_and_space(
        &problem,
        space,
        options.perturbation.as_deref(),
        options.extremum,
    )?;
    // The enumerator only adds the trapness of `space` in the selected context. All user
    // constraints on `space` are already asserted in the problem and stay ordinary constraints.
    match options.perturbation.as_deref() {
        Some(perturbation) => {
            problem.assert_perturbed_constraint(perturbation, SpaceIsTrapSpace::new(space))?
        }
        None => problem.assert_constraint(SpaceIsTrapSpace::new(space))?,
    }

    info!(
        "{} trap spaces: start space={space} variables={} encoding={:?} max_solutions={:?}.",
        match options.extremum {
            TrapSpaceExtremum::Maximal => "Maximal",
            TrapSpaceExtremum::Minimal => "Minimal",
        },
        variables.len(),
        options.encoding,
        options.max_solutions,
    );

    let mut encoder = ProblemEncoder::prepare(
        problem,
        options.propagate_observations,
        options.encoding,
        options.optimize_boolean_quantifiers,
        options.max_spec_expansion_arity,
    )?;
    if !encoder.check_sidecars()? {
        // A sidecar check failed, so the inference problem has no valid network.
        return Ok(0);
    }
    // `FORBIDDEN` is the same strategy used by the explicit soft-constraint check above; it
    // also protects against a soft constraint getting past that check.
    let mut solver = encoder.into_solver(SoftConstraintStrategy::FORBIDDEN, None)?;
    if let Some(trap_spaces) = solver.find_extension_mut::<InstantiatedEagerTrapSpaces>() {
        trap_spaces.set_cnf_expansion_cutoff(options.cnf_expansion_cutoff);
    }
    if let Some(trap_spaces) = solver.find_extension_mut::<InstantiatedLazyTrapSpaces>() {
        trap_spaces.set_defer_consistency_lemmas(options.defer_lazy_consistency_lemmas);
        trap_spaces.set_cnf_expansion_cutoff(options.cnf_expansion_cutoff);
    }
    if options.bias_subspaces_to_any {
        encoder.bias_subspaces_to_any(&mut solver);
    }
    let perturbation_encoder = options
        .perturbation
        .as_deref()
        .map(|name| encoder.perturbation_encoder(name));
    let trap_encoder: &dyn Encoder = match &perturbation_encoder {
        Some(encoder) => encoder,
        None => &encoder,
    };
    enumerate_levels(
        &encoder,
        trap_encoder,
        &mut solver,
        space,
        &variables,
        options,
        &mut callback,
    )
}

/// Stream maximal trap spaces; see [`for_each_extremal_trap_space`]. `options.extremum` is forced to
/// [`TrapSpaceExtremum::Maximal`].
pub fn for_each_maximal_trap_space<F>(
    problem: InferenceProblem,
    space: &str,
    options: &ExtremalTrapSpacesOptions,
    callback: F,
) -> Result<usize, anyhow::Error>
where
    F: FnMut(&BTreeMap<VariableId, SpaceValue>) -> anyhow::Result<()>,
{
    let options = with_extremum(options, TrapSpaceExtremum::Maximal);
    for_each_extremal_trap_space(problem, space, &options, callback)
}

/// Stream minimal trap spaces; see [`for_each_extremal_trap_space`]. `options.extremum` is forced to
/// [`TrapSpaceExtremum::Minimal`].
pub fn for_each_minimal_trap_space<F>(
    problem: InferenceProblem,
    space: &str,
    options: &ExtremalTrapSpacesOptions,
    callback: F,
) -> Result<usize, anyhow::Error>
where
    F: FnMut(&BTreeMap<VariableId, SpaceValue>) -> anyhow::Result<()>,
{
    let options = with_extremum(options, TrapSpaceExtremum::Minimal);
    for_each_extremal_trap_space(problem, space, &options, callback)
}

/// Reject unsupported problems and check that the selected `space` is declared.
fn validate_problem_and_space(
    problem: &InferenceProblem,
    space: &str,
    perturbation: Option<&str>,
    extremum: TrapSpaceExtremum,
) -> Result<Vec<VariableId>, anyhow::Error> {
    if problem.get_space(space).is_none() {
        bail!(
            "The inference problem does not declare space `{space}`, which was selected for {} trap space enumeration.",
            extremum.label()
        );
    }
    if let Some(perturbation) = perturbation {
        validate_concrete_fixed_perturbation(problem, perturbation, extremum)?;
    }
    if problem
        .constraints()
        .any(|(constraint, _)| constraint.soft_priority_class().is_some())
    {
        bail!(
            "{} trap space enumeration only supports hard constraints (the problem contains a soft constraint).",
            extremum.label()
        );
    }
    Ok(problem.variables().collect())
}

/// Tracking issue for perturbations that the enumeration does not support yet.
const ABSTRACT_PERTURBATION_ISSUE: &str =
    "https://github.com/sybila/biodivine-algo-smt-inference/issues/18";

/// Check that `perturbation` is declared and has only entries that are applied unconditionally
/// (`must`) with fixed constant values.
fn validate_concrete_fixed_perturbation(
    problem: &InferenceProblem,
    perturbation: &str,
    extremum: TrapSpaceExtremum,
) -> Result<(), anyhow::Error> {
    let Some(entries) = problem.get_perturbation(perturbation) else {
        bail!(
            "The inference problem does not declare perturbation `{perturbation}`, which was selected for {} trap space enumeration.",
            extremum.label()
        );
    };
    // Validate element references and fixed values first, so the error path below never formats
    // an invalid element via `element.name(problem)`.
    problem.validate_perturbations()?;
    for (element, entry) in entries {
        let kind = match (entry.mode, entry.value) {
            (PerturbationMode::Must, PerturbationValue::Fixed(_)) => continue,
            (PerturbationMode::May, PerturbationValue::Fixed(_)) => "candidate entry (`may`)",
            (PerturbationMode::Must, PerturbationValue::Inferred) => "inferred value (`?`)",
            (PerturbationMode::May, PerturbationValue::Inferred) => {
                "candidate entry (`may`) with an inferred value (`?`)"
            }
        };
        bail!(
            "{} trap space enumeration only supports concrete fixed perturbations (entries applied unconditionally with fixed constant values), but perturbation `{perturbation}` has a {kind} for `{}`. Abstract/inferred perturbations are not supported yet; see {ABSTRACT_PERTURBATION_ISSUE}.",
            extremum.label(),
            element.name(problem)
        );
    }
    Ok(())
}

/// Temporary assumptions for level `k`: at most `k` (maximal) resp. at least `k` (minimal) of
/// the `fixed_atoms` are true. The vacuous bound (`k` is the number of variables for maximal,
/// `k = 0` for minimal) is omitted.
fn level_assumption(fixed_atoms: &[Bool], k: usize, extremum: TrapSpaceExtremum) -> Vec<Bool> {
    let vacuous = match extremum {
        TrapSpaceExtremum::Maximal => k >= fixed_atoms.len(),
        TrapSpaceExtremum::Minimal => k == 0,
    };
    if vacuous {
        return Vec::new();
    }
    let values = fixed_atoms.iter().map(|atom| (atom, 1)).collect::<Vec<_>>();
    let bound = i32::try_from(k).expect("the number of variables fits in i32");
    vec![match extremum {
        TrapSpaceExtremum::Maximal => Bool::pb_le(&values, bound),
        TrapSpaceExtremum::Minimal => Bool::pb_ge(&values, bound),
    }]
}

/// Decode the concrete space assignment from `model`.
///
/// [`ProblemEncoder`] asserts that every space is non-empty (`low <= high`), so a decoded `None`
/// would be a correctness violation.
fn decode_space_assignment(
    encoder: &ProblemEncoder,
    space: &str,
    model: &Model,
) -> BTreeMap<VariableId, SpaceValue> {
    encoder
        .decode_space(space, model)
        .into_iter()
        .map(|(variable, value)| {
            let value = value.unwrap_or_else(|| {
                panic!(
                    "Correctness violation: the solver produced an empty space (variable `{}`).",
                    encoder.problem[variable].name
                )
            });
            (variable, value)
        })
        .collect()
}

/// Enumerate levels by a bound `k` on the number of variables fixed by `M` (increasing for
/// maximal, decreasing for minimal trap spaces), streaming each found space and blocking it.
fn enumerate_levels<F>(
    encoder: &ProblemEncoder,
    trap_encoder: &dyn Encoder,
    solver: &mut Solver,
    space: &str,
    variables: &[VariableId],
    options: &ExtremalTrapSpacesOptions,
    callback: &mut F,
) -> Result<usize, anyhow::Error>
where
    F: FnMut(&BTreeMap<VariableId, SpaceValue>) -> anyhow::Result<()>,
{
    let mut count = 0;
    let mut total_checks = 0usize;
    let mut total_blockers = 0usize;
    let mut total_blocker_variables = 0usize;
    let mut total_witness_applications = 0usize;
    let mut total_witness_constants = 0usize;
    let mut total_any_witness_arguments = 0usize;
    let mut total_formula_terms = 0usize;
    let max_solutions = options.max_solutions;
    let fixed_atoms = variables
        .iter()
        .map(|variable| {
            let (low, high) = space_bounds(encoder, space, *variable);
            low.iff(&high)
        })
        .collect::<Vec<_>>();

    // Maximal: k = 0..=number of variables with "at most k variables of M are fixed"; the
    // last level is vacuous, so after it finishes there is nothing left to enumerate.
    // Minimal: the dual, k = number of variables..=0 with "at least k variables of M are
    // fixed"; the last level (k = 0) is vacuous.
    let levels: Vec<usize> = match options.extremum {
        TrapSpaceExtremum::Maximal => (0..=variables.len()).collect(),
        TrapSpaceExtremum::Minimal => (0..=variables.len()).rev().collect(),
    };
    let log_prefix = match options.extremum {
        TrapSpaceExtremum::Maximal => "Maximal trap spaces",
        TrapSpaceExtremum::Minimal => "Minimal trap spaces",
    };
    for k in levels {
        if max_solutions.is_some_and(|limit| count >= limit) {
            break;
        }
        let level_start = Instant::now();
        info!("{log_prefix}: level_start level={k}");
        let mut level_checks = 0usize;
        let mut level_spaces = 0usize;
        let mut level_blockers = 0usize;
        let mut level_blocker_variables = 0usize;
        let mut level_witness_applications = 0usize;
        let mut level_witness_constants = 0usize;
        let mut level_any_witness_arguments = 0usize;
        let mut level_formula_terms = 0usize;

        let assumption = level_assumption(&fixed_atoms, k, options.extremum);

        loop {
            if max_solutions.is_some_and(|limit| count >= limit) {
                break;
            }
            level_checks += 1;
            total_checks += 1;
            let Some(model) = solver.check_with_assumptions(&assumption)? else {
                break;
            };
            let found = decode_space_assignment(encoder, space, &model);
            callback(&found)?;
            count += 1;
            level_spaces += 1;

            if max_solutions.is_some_and(|limit| count >= limit) {
                break;
            }
            // If this blocker is identically `false` (e.g. the universal trap space for
            // maximal, or a singleton for minimal enumeration), Z3 handles it and later checks
            // are UNSAT; no special-case early stop is needed.
            let (blocker, stats) = mk_blocker_with_stats(
                encoder,
                trap_encoder,
                space,
                &found,
                options.witness_expansion_cutoff,
                options.extremum,
            );
            solver.assert(&blocker)?;
            level_blockers += 1;
            total_blockers += 1;
            level_blocker_variables += stats.variables;
            total_blocker_variables += stats.variables;
            level_witness_applications += stats.witness_applications;
            total_witness_applications += stats.witness_applications;
            level_witness_constants += stats.witness_constants;
            total_witness_constants += stats.witness_constants;
            level_any_witness_arguments += stats.any_witness_arguments;
            total_any_witness_arguments += stats.any_witness_arguments;
            level_formula_terms += stats.formula_terms;
            total_formula_terms += stats.formula_terms;
        }

        info!(
            "{log_prefix}: level_done level={k} checks={level_checks} spaces={level_spaces} blockers={level_blockers} blocker_variables={level_blocker_variables} witness_applications={level_witness_applications} witness_constants={level_witness_constants} any_witness_arguments={level_any_witness_arguments} formula_terms={level_formula_terms} elapsed_ms={}",
            level_start.elapsed().as_millis()
        );
    }

    info!(
        "{log_prefix}: done spaces={count} checks={total_checks} blockers={total_blockers} blocker_variables={total_blocker_variables} witness_applications={total_witness_applications} witness_constants={total_witness_constants} any_witness_arguments={total_any_witness_arguments} formula_terms={total_formula_terms}."
    );

    Ok(count)
}

/// The concrete interval of a [`SpaceValue`].
fn value_bounds(value: SpaceValue) -> (bool, bool) {
    match value {
        SpaceValue::Zero => (false, false),
        SpaceValue::One => (true, true),
        SpaceValue::Any => (false, true),
    }
}

/// The `(low, high)` bounds of a Boolean interval.
type BoundInterval = (Bool, Bool);

/// The bounds of the symbolic `space` and the concrete space assignment `X`, in the problem's
/// variable order.
fn relation_bounds(
    encoder: &ProblemEncoder,
    space: &str,
    assignment: &BTreeMap<VariableId, SpaceValue>,
) -> (Vec<BoundInterval>, Vec<BoundInterval>) {
    let variables = encoder.problem().variables().collect::<Vec<_>>();
    let symbolic = variables
        .iter()
        .map(|variable| space_bounds(encoder, space, *variable))
        .collect();
    let concrete = variables
        .iter()
        .map(|variable| {
            let (low, high) = value_bounds(assignment[variable]);
            (Bool::from_bool(low), Bool::from_bool(high))
        })
        .collect();
    (symbolic, concrete)
}

/// Default maximum number of non-monotonic `*` regulators for which `¬TrapSpace(X)` expands the
/// box to extreme points (`2^k` applications) instead of using a fresh witness constant.
const DEFAULT_WITNESS_EXPANSION_CUTOFF: usize = 5;

/// The Boolean formula `¬TrapSpace(X)` for a concrete Boolean space assignment `X` of the
/// problem's variables.
///
/// `TrapSpace(X)` holds iff, for every variable `v`, every input in the box `X` (projected to
/// the regulators of `v`) produces an output in `X[v]`. Its negation is therefore a disjunction
/// over variables of an existential witness: an input in the box whose output is outside `X[v]`.
/// For a Boolean box, a witness input is assembled from constants (for fixed values) and fresh
/// constants (for `*` values). If `X[v] = *`, no input can violate the condition, so there is no
/// disjunct for `v`.
///
/// Fresh witness constants are shared across variables by argument position: the per-variable
/// violations form a disjunction, so `∃ w (∨_v violation_v(w))` is equivalent to
/// `∨_v ∃ w violation_v(w)` and at most the highest indegree many constants are needed. Distinct
/// argument positions of one variable still use distinct constants.
///
/// For a variable whose box has at most the configured
/// [`ExtremalTrapSpacesOptions::witness_expansion_cutoff`] non-monotonic `*` regulators (default 5),
/// the violating input is enumerated concretely instead of being represented by a fresh witness
/// constant. The concrete points are the worst-case extreme point of the monotone regulators
/// (maximum for required `0`, minimum for required `1`) combined with every value of the
/// non-monotonic `*` regulators. This keeps the formula exact while reusing the same function
/// applications across blockers, so the instantiated monotonicity and trap-space extensions do
/// not keep generating lemmas for fresh witness points. Larger boxes keep the compact
/// fresh-witness encoding (`2^k` would be too large).
///
/// The result is a formula over the update functions of the network encoded by `encoder` (the
/// wild-type encoder, or the [`crate::bn_inference::PerturbationEncoder`] of a concrete fixed
/// perturbation); the fresh witness constants are existentially chosen by the surrounding solver
/// query. Under a perturbation, the update function call replaces perturbed regulator arguments
/// and perturbed variable outputs, so the witnesses are interpreted in the perturbed network.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn mk_not_trap_space_formula(
    encoder: &dyn Encoder,
    assignment: &BTreeMap<VariableId, SpaceValue>,
) -> Bool {
    mk_not_trap_space_formula_with_stats(encoder, assignment, DEFAULT_WITNESS_EXPANSION_CUTOFF).0
}

/// Number of non-monotonic `*` regulators for which `¬TrapSpace(X)` expands the box to extreme
/// points, or `None` when the compact fresh-witness encoding should be used instead.
///
/// For an uninterpreted function this is the old concrete-expansion path, now counting only the
/// non-monotonic `*` regulators (monotone ones take their worst-case extreme value). For a fully
/// specified function it requires at least one declared monotone argument, since otherwise one
/// fresh witness expression is cheaper than enumerating the box.
fn extreme_expansion_non_monotone_count(
    encoder: &dyn Encoder,
    variable: VariableId,
    regulators: &[VariableId],
    assignment: &BTreeMap<VariableId, SpaceValue>,
    expansion_cutoff: usize,
) -> Option<usize> {
    let is_uninterpreted = encoder.problem()[variable].update_expression().is_none();
    let empty = BTreeMap::new();
    let monotone_arguments = encoder
        .update_function_monotone_arguments(variable)
        .unwrap_or(&empty);
    if !is_uninterpreted && monotone_arguments.is_empty() {
        return None;
    }
    let count = regulators
        .iter()
        .enumerate()
        .filter(|(index, regulator)| {
            assignment[regulator] == SpaceValue::Any
                && !is_monotone_argument(monotone_arguments, *index)
        })
        .count();
    (count <= expansion_cutoff).then_some(count)
}

/// [`mk_not_trap_space_formula`] with an explicit cutoff on the number of non-monotonic `*`
/// regulators for which the box is expanded to extreme points instead of using fresh witness
/// constants. With declared monotone regulators, a cutoff of `0` still expands boxes whose `*`
/// regulators are all monotone (or fixed). Used by tests to exercise both expansion paths; on
/// networks without declared monotonicity a cutoff of `0` selects the fresh-witness path.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn mk_not_trap_space_formula_with_cutoff(
    encoder: &dyn Encoder,
    assignment: &BTreeMap<VariableId, SpaceValue>,
    expansion_cutoff: usize,
) -> Bool {
    mk_not_trap_space_formula_with_stats(encoder, assignment, expansion_cutoff).0
}

/// Build [`mk_not_trap_space_formula_with_cutoff`] and its size statistics in one pass.
fn mk_not_trap_space_formula_with_stats(
    encoder: &dyn Encoder,
    assignment: &BTreeMap<VariableId, SpaceValue>,
    expansion_cutoff: usize,
) -> (Bool, WitnessStats) {
    let mut violations = Vec::new();
    let mut witnesses: Vec<Bool> = Vec::new();
    let mut stats = WitnessStats::default();
    for (variable, output_value) in assignment {
        // If the output is `*`, no input can violate the trap-space condition.
        let (required_low, required_high) = value_bounds(*output_value);
        if required_low != required_high {
            continue;
        }
        let required = required_low;
        let regulators = encoder.problem()[*variable]
            .regulators_iter()
            .collect::<Vec<_>>();

        if let Some(non_monotone_any) = extreme_expansion_non_monotone_count(
            encoder,
            *variable,
            &regulators,
            assignment,
            expansion_cutoff,
        ) {
            // Expand the box to the extreme input points that can violate the required output.
            // With monotonicity, a violating input exists iff the worst-case extreme point
            // violates: the maximum point for required `0`, the minimum point for required `1`.
            // Non-monotonic `*` regulators are enumerated over both values. These applications
            // are reused between blockers, instead of creating fresh witness constants.
            stats.witness_applications += 1usize << non_monotone_any;
            let bounds = regulators
                .iter()
                .map(|regulator| {
                    let (low, high) = value_bounds(assignment[regulator]);
                    (Bool::from_bool(low), Bool::from_bool(high))
                })
                .collect::<Vec<_>>();
            let empty = BTreeMap::new();
            let monotone_arguments = encoder
                .update_function_monotone_arguments(*variable)
                .unwrap_or(&empty);
            let inputs = boolean_box_extremes(&bounds, monotone_arguments)
                .into_iter()
                .map(|extremes| {
                    if required {
                        extremes.minimum
                    } else {
                        extremes.maximum
                    }
                });
            for args in inputs {
                let output = encoder
                    .mk_update_function_call(
                        *variable,
                        &args.iter().cloned().map(Into::into).collect::<Vec<_>>(),
                    )
                    .as_bool()
                    .expect("Correctness violation: Trap spaces are Boolean only.")
                    .clone();
                let violation = if required { output.not() } else { output };
                violations.push(violation);
            }
            continue;
        }

        stats.witness_applications += 1;
        let mut args = Vec::new();
        for (index, regulator) in regulators.into_iter().enumerate() {
            let arg = match assignment[&regulator] {
                SpaceValue::Zero => Bool::from_bool(false),
                SpaceValue::One => Bool::from_bool(true),
                // For Boolean variables, any constant is inside the `*` interval.
                SpaceValue::Any => {
                    // Witnesses are shared by argument position across variables (see above).
                    while witnesses.len() <= index {
                        witnesses.push(Bool::fresh_const("__trap_space_witness"));
                    }
                    stats.witness_constants = stats.witness_constants.max(index + 1);
                    stats.any_witness_arguments += 1;
                    witnesses[index].clone()
                }
            };
            args.push(arg);
        }

        let output = encoder
            .mk_update_function_call(
                *variable,
                &args.iter().cloned().map(Into::into).collect::<Vec<_>>(),
            )
            .as_bool()
            .expect("Correctness violation: Trap spaces are Boolean only.")
            .clone();

        let violation = if required { output.not() } else { output };
        violations.push(violation);
    }
    (Bool::or(&violations), stats)
}

/// Size statistics of the `¬TrapSpace(X)` part of one blocker.
#[derive(Clone, Copy, Debug, Default)]
struct WitnessStats {
    /// Number of function applications in the formula (including concretely expanded inputs).
    witness_applications: usize,
    /// Number of fresh witness constants allocated (the length of the shared witness vector).
    witness_constants: usize,
    /// Total number of argument positions filled with a fresh witness constant.
    any_witness_arguments: usize,
}

/// Size statistics of one blocker formula.
#[derive(Clone, Copy, Debug, Default)]
struct BlockerStats {
    /// Number of variables in the concrete space `X`.
    variables: usize,
    /// Number of function applications in `¬TrapSpace(X)` (including concretely expanded
    /// input points for small boxes).
    witness_applications: usize,
    /// Number of fresh witness constants used by `¬TrapSpace(X)`.
    witness_constants: usize,
    /// Total number of argument positions filled with a fresh witness constant.
    any_witness_arguments: usize,
    /// Approximate number of leaf terms in the blocker: `M != X` (2 per variable),
    /// `M ⊆ X` (2 per variable), and the `¬TrapSpace(X)` application terms.
    formula_terms: usize,
}

/// The blocking formula added after finding the concrete space `X`:
/// `M != X ∧ (¬TrapSpace(X) ∨ ¬(M ⊆ X))` for maximal, resp.
/// `M != X ∧ (¬TrapSpace(X) ∨ ¬(X ⊆ M))` for minimal enumeration, with its size statistics.
/// In both cases the second disjunct is the negation of the found space being a (non-strict)
/// super- resp. sub-space of the candidate, so a candidate that would be hidden by `X` is
/// excluded only while `X` remains a trap space of the current network.
fn mk_blocker_with_stats(
    encoder: &ProblemEncoder,
    trap_encoder: &dyn Encoder,
    space: &str,
    assignment: &BTreeMap<VariableId, SpaceValue>,
    expansion_cutoff: usize,
    extremum: TrapSpaceExtremum,
) -> (Bool, BlockerStats) {
    let (symbolic, concrete) = relation_bounds(encoder, space, assignment);
    let not_exact = SpaceRelationKind::Equal
        .mk_formula(&symbolic, &concrete)
        .not();
    let not_subspace = match extremum {
        // Maximal: exclude future candidates `M` that are subspaces of `X`.
        TrapSpaceExtremum::Maximal => SpaceRelationKind::Subspace
            .mk_formula(&symbolic, &concrete)
            .not(),
        // Minimal: exclude future candidates `M` that are superspaces of `X`.
        TrapSpaceExtremum::Minimal => SpaceRelationKind::Subspace
            .mk_formula(&concrete, &symbolic)
            .not(),
    };
    let (not_trap, witness) =
        mk_not_trap_space_formula_with_stats(trap_encoder, assignment, expansion_cutoff);
    let stats = BlockerStats {
        variables: assignment.len(),
        witness_applications: witness.witness_applications,
        witness_constants: witness.witness_constants,
        any_witness_arguments: witness.any_witness_arguments,
        formula_terms: 4 * assignment.len() + witness.witness_applications,
    };
    (
        Bool::and(&[not_exact, Bool::or(&[not_trap, not_subspace])]),
        stats,
    )
}
