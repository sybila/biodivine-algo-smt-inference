//! Enumeration of *maximal* trap spaces across all networks satisfying an inference problem.
//!
//! Given an [`InferenceProblem`] `P` (with valid networks `N(P)`), a concrete target space
//! `S`, and a network context (the wild type by default, or the network under a selected named
//! concrete fixed perturbation; see [`MaximalTrapSpacesOptions::perturbation`]),
//! [`enumerate_maximal_trap_spaces`] returns
//!
//! ```text
//! { T ⊆ S | ∃ N ∈ N(P): T is a trap space of N in the selected context
//!                       and no U with T ⊊ U ⊆ S is a trap space of N in that context }.
//! ```
//!
//! The result is the union over all valid networks: a space is reported if *some* valid network
//! witnesses it, and each distinct space is reported once. Maximality is assessed within the
//! target space `S`.
//!
//! # Algorithm
//!
//! A fresh candidate space `T` is declared and constrained to be a trap space and a subspace of
//! `target`. The candidate trap-space constraint is added in the selected network context: as an
//! ordinary wild-type constraint by default, or under the selected perturbation via
//! [`crate::bn_inference::InferenceProblem::assert_perturbed_constraint`], so that trapness uses
//! the [`crate::bn_inference::PerturbationEncoder`] (perturbed regulator arguments and
//! perturbed variable outputs). Candidates are then enumerated by an increasing bound `k` on the
//! number of target-free variables that `T` fixes:
//!
//! 1. For `k = 0, 1, ..., number of target-free variables`, solve under the temporary assumption
//!    "at most `k` target-free variables are fixed by `T`" (see
//!    [`crate::smt_solver::Solver::check_with_assumptions`]). With
//!    [`MaximalTrapSpacesOptions::include_target`] set to `false`, the target is excluded:
//!    enumeration starts at `k = 1` and every candidate must fix at least one target-free
//!    variable, so maximality is assessed among proper subspaces of the target.
//! 2. After finding a concrete space `T = X`, add the permanent blocking formula
//!
//!    ```text
//!    T != X  ∧  (¬TrapSpace(X) ∨ ¬(T ⊆ X)).
//!    ```
//!
//!    `T != X` reports each distinct space once. The second conjunct excludes subspaces of a
//!    larger trap space of the same network, while leaving the same `T` available for another
//!    network in which `X` is not a trap space. `¬TrapSpace(X)` is quantifier-free (see
//!    [`mk_not_trap_space_formula`]) and is built with the encoder of the selected context, so
//!    its witness update-function calls also go through the
//!    [`crate::bn_inference::PerturbationEncoder`] under a perturbation.
//! 3. An UNSAT level only finishes the current bound: the loop continues with `k + 1`.
//!
//! Use [`for_each_maximal_trap_space`] for a streaming callback API and
//! [`MaximalTrapSpacesOptions::max_solutions`] to limit the number of reported spaces.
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
//!   the outer loop must change the temporary level assumption ("at most `k` target-free
//!   variables are fixed") between checks, and an UNSAT result under one assumption only ends
//!   that level; the extension callbacks have no access to the check's assumptions or to that
//!   loop control.
//! - The conditional blocker is not a projection block of a decoded solution. It relates the
//!   hidden candidate space `T` to the found space `X` and is conditional on a property of the
//!   current network (`TrapSpace(X)`). `ProjectionEnumeration`, which blocks all future models
//!   agreeing on a fixed projection, cannot express this, and the blocker cannot become a
//!   static lemma because the same `T` must remain available for a different witness network.
//! - The candidate space and its trap-space / target-subspace constraints are added before
//!   `ProblemEncoder::prepare`, so all existing encoders and extensions (monotonicity, trap
//!   spaces, CEGAR properties) handle them as ordinary constraints. The driver reports spaces,
//!   not decoded inference solutions, and only uses each model to read `T`.
//!
//! In short, this is ordered enumeration driven by temporary assumptions and custom conditional
//! blockers, not CEGAR refinement of the encoded network theory. The only CEGAR involved is the
//! existing `all_fixed_points` extension, which runs unchanged inside the solver.

use crate::bn_inference::constraints::{SpaceIsTrapSpace, VariableInSpaceBinding};
use crate::bn_inference::{
    DEFAULT_MAX_SPEC_EXPANSION_ARITY, Encoder, InferenceProblem, PerturbationMode,
    PerturbationValue, ProblemEncoder, SpaceValue,
};
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use crate::smt_solver::{Monotonicity, SoftConstraintStrategy, Solver};
use anyhow::bail;
use biodivine_lib_param_bn::VariableId;
use log::info;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;
use z3::Model;
use z3::ast::Bool;

/// Settings of [`enumerate_maximal_trap_spaces`].
#[derive(Clone, Debug)]
pub struct MaximalTrapSpacesOptions {
    /// The monotonicity / trap-space encoding used to build the solver (see
    /// [`MonotonicityEncoding`]).
    pub encoding: MonotonicityEncoding,
    /// Forwarded to [`ProblemEncoder::prepare`]: inline observations fixed by constraints.
    pub propagate_observations: bool,
    /// Forwarded to [`ProblemEncoder::prepare`]: simplify Boolean universal quantifiers.
    pub optimize_boolean_quantifiers: bool,
    /// Forwarded to [`ProblemEncoder::prepare`]: the largest arity of a fully specified update
    /// function whose specification is expanded into a quantifier-free formula. Wider functions
    /// keep a quantified specification, which Z3 may fail to decide when the space bounds are
    /// symbolic.
    pub max_spec_expansion_arity: usize,
    /// Whether the target space itself is a candidate. If `false`, enumeration starts at level
    /// `k = 1` and `T` must be a proper subspace of the target, so maximality is assessed among
    /// proper subspaces of the target.
    pub include_target: bool,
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
}

impl Default for MaximalTrapSpacesOptions {
    fn default() -> Self {
        MaximalTrapSpacesOptions {
            encoding: MonotonicityEncoding::InstantiatedEager,
            propagate_observations: true,
            optimize_boolean_quantifiers: true,
            max_spec_expansion_arity: DEFAULT_MAX_SPEC_EXPANSION_ARITY,
            include_target: true,
            max_solutions: None,
            perturbation: None,
            witness_expansion_cutoff: DEFAULT_WITNESS_EXPANSION_CUTOFF,
        }
    }
}

/// Enumerate all maximal trap spaces (within `target`) over all networks satisfying `problem`.
///
/// `target` must assign a value to every variable of `problem`. The result contains one
/// assignment for each distinct maximal trap space; the order is not significant. If the
/// inference problem has no valid network, the result is empty.
///
/// This is a convenience wrapper around [`for_each_maximal_trap_space`]; `options.max_solutions`
/// limits the length of the returned vector.
///
/// The method treats every inference constraint as hard and supports Boolean models only. Trap
/// spaces are evaluated for the wild-type network by default, or for the network under the
/// selected named perturbation when [`MaximalTrapSpacesOptions::perturbation`] is set; a
/// perturbation must be declared in the problem and consist only of `must` entries with fixed
/// constant values (inferred values and candidates are rejected; see issue
/// <https://github.com/sybila/biodivine-algo-smt-inference/issues/18>). An [`Err`] is returned
/// when the problem, the target, or the selected perturbation are invalid or unsupported, or when
/// the underlying solver / encoder fails.
pub fn enumerate_maximal_trap_spaces(
    problem: InferenceProblem,
    target: &BTreeMap<VariableId, SpaceValue>,
    options: &MaximalTrapSpacesOptions,
) -> Result<Vec<BTreeMap<VariableId, SpaceValue>>, anyhow::Error> {
    let mut results = Vec::new();
    for_each_maximal_trap_space(problem, target, options, |space| {
        results.push(space.clone());
        Ok(())
    })?;
    Ok(results)
}

/// Enumerate all maximal trap spaces (within `target`) over all networks satisfying `problem`,
/// streaming each distinct space to `callback` as soon as it is found.
///
/// `callback` is called once per distinct space in discovery order. If it returns an error, the
/// enumeration stops and that error is returned. The return value is the number of spaces
/// reported. `options.max_solutions` stops the enumeration early as soon as that many spaces
/// have been reported.
///
/// Validation, the supported problems, and the perturbation context are the same as for
/// [`enumerate_maximal_trap_spaces`]: Boolean hard-constraint problems only, wild type by default
/// (`perturbation: None`), and a selected perturbation must be concrete fixed (`must` with fixed
/// constant values), with inferred values and candidates rejected (see
/// [`MaximalTrapSpacesOptions::perturbation`] and issue
/// <https://github.com/sybila/biodivine-algo-smt-inference/issues/18>).
pub fn for_each_maximal_trap_space<F>(
    mut problem: InferenceProblem,
    target: &BTreeMap<VariableId, SpaceValue>,
    options: &MaximalTrapSpacesOptions,
    mut callback: F,
) -> Result<usize, anyhow::Error>
where
    F: FnMut(&BTreeMap<VariableId, SpaceValue>) -> anyhow::Result<()>,
{
    let variables = validate_problem_and_target(&problem, target, options.perturbation.as_deref())?;
    let candidate_space = fresh_candidate_space_name(&problem);
    problem.declare_space(&candidate_space)?;
    match options.perturbation.as_deref() {
        Some(perturbation) => problem
            .assert_perturbed_constraint(perturbation, SpaceIsTrapSpace::new(&candidate_space))?,
        None => problem.assert_constraint(SpaceIsTrapSpace::new(&candidate_space))?,
    }
    let target_free_variables =
        assert_candidate_is_subspace(&mut problem, &candidate_space, &variables, target)?;

    info!(
        "Maximal trap spaces: start variables={} free_variables={} include_target={} encoding={:?} max_solutions={:?}.",
        variables.len(),
        target_free_variables.len(),
        options.include_target,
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
        &candidate_space,
        &target_free_variables,
        options,
        &mut callback,
    )
}

/// Reject unsupported problems and check that `target` assigns exactly the problem's variables.
fn validate_problem_and_target(
    problem: &InferenceProblem,
    target: &BTreeMap<VariableId, SpaceValue>,
    perturbation: Option<&str>,
) -> Result<Vec<VariableId>, anyhow::Error> {
    if let Some(perturbation) = perturbation {
        validate_concrete_fixed_perturbation(problem, perturbation)?;
    }
    if problem
        .constraints()
        .any(|(constraint, _)| constraint.soft_priority_class().is_some())
    {
        bail!(
            "Maximal trap space enumeration only supports hard constraints (the problem contains a soft constraint)."
        );
    }

    let variables = problem.variables().collect::<Vec<_>>();
    for variable in &variables {
        if !target.contains_key(variable) {
            bail!(
                "The target space does not assign a value to variable `{}`.",
                problem[*variable].name
            );
        }
    }
    if target.len() != variables.len() {
        bail!(
            "The target space assigns values to variables that are not part of the inference problem."
        );
    }
    Ok(variables)
}

/// Tracking issue for perturbations that the enumeration does not support yet.
const ABSTRACT_PERTURBATION_ISSUE: &str =
    "https://github.com/sybila/biodivine-algo-smt-inference/issues/18";

/// Check that `perturbation` is declared and has only entries that are applied unconditionally
/// (`must`) with fixed constant values.
fn validate_concrete_fixed_perturbation(
    problem: &InferenceProblem,
    perturbation: &str,
) -> Result<(), anyhow::Error> {
    let Some(entries) = problem.get_perturbation(perturbation) else {
        bail!(
            "The inference problem does not declare perturbation `{perturbation}`, which was selected for maximal trap space enumeration."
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
            "Maximal trap space enumeration only supports concrete fixed perturbations (entries applied unconditionally with fixed constant values), but perturbation `{perturbation}` has a {kind} for `{}`. Abstract/inferred perturbations are not supported yet; see {ABSTRACT_PERTURBATION_ISSUE}.",
            element.name(problem)
        );
    }
    Ok(())
}

/// An internal candidate space name that does not clash with a declared space or its bound
/// states.
fn fresh_candidate_space_name(problem: &InferenceProblem) -> String {
    (0usize..)
        .map(|i| {
            if i == 0 {
                "__maximal_trap_space".to_string()
            } else {
                format!("__maximal_trap_space_{i}")
            }
        })
        .find(|name| {
            problem.get_space(name).is_none()
                && !problem.has_state(&format!("{name}__low"))
                && !problem.has_state(&format!("{name}__high"))
        })
        .expect("An unused internal space name always exists.")
}

/// Constrain the candidate space to be a subspace of `target` and return its target-free
/// variables.
fn assert_candidate_is_subspace(
    problem: &mut InferenceProblem,
    candidate_space: &str,
    variables: &[VariableId],
    target: &BTreeMap<VariableId, SpaceValue>,
) -> Result<Vec<VariableId>, anyhow::Error> {
    // In Boolean models, a variable fixed in `target` has only one admissible subspace value,
    // so it is enough to bind the candidate to that value. Variables fixed by `target` are
    // then not counted by the level constraint.
    let mut target_free_variables = Vec::new();
    for variable in variables {
        match target[variable] {
            SpaceValue::Any => target_free_variables.push(*variable),
            value => {
                problem.assert_constraint(VariableInSpaceBinding::new(
                    candidate_space,
                    *variable,
                    BTreeSet::from([value]),
                ))?;
            }
        }
    }
    Ok(target_free_variables)
}

/// Temporary assumptions for level `k`: at most `k` target-free variables are fixed by `T`.
/// If `include_target` is `false`, also require at least one target-free variable to be fixed
/// (i.e. `T != target`). At the final level the cardinality bound is vacuous and omitted.
fn level_assumption(
    encoder: &ProblemEncoder,
    candidate_space: &str,
    target_free_variables: &[VariableId],
    k: usize,
    include_target: bool,
) -> Vec<Bool> {
    let fixed_atoms = target_free_variables
        .iter()
        .map(|variable| {
            let (low, high) = candidate_bounds(encoder, candidate_space, *variable);
            low.iff(&high)
        })
        .collect::<Vec<_>>();

    let mut assumptions = Vec::new();
    if !include_target {
        assumptions.push(Bool::or(&fixed_atoms));
    }
    if k < target_free_variables.len() {
        let values = fixed_atoms.iter().map(|atom| (atom, 1)).collect::<Vec<_>>();
        assumptions.push(Bool::pb_le(
            &values,
            i32::try_from(k).expect("the number of variables fits in i32"),
        ));
    }
    assumptions
}

/// Decode the concrete candidate space from `model`; an empty space is an error.
fn decode_candidate_space(
    encoder: &ProblemEncoder,
    candidate_space: &str,
    model: &Model,
) -> Result<BTreeMap<VariableId, SpaceValue>, anyhow::Error> {
    let decoded = encoder.decode_space(candidate_space, model);
    decoded
        .iter()
        .map(|(variable, value)| {
            value.map(|value| (*variable, value)).ok_or_else(|| {
                anyhow::anyhow!(
                    "The solver produced an empty candidate space (variable `{}`).",
                    encoder.problem[*variable].name
                )
            })
        })
        .collect::<Result<BTreeMap<_, _>, _>>()
}

/// Enumerate candidates by increasing level `k`, streaming each found space and blocking it.
fn enumerate_levels<F>(
    encoder: &ProblemEncoder,
    trap_encoder: &dyn Encoder,
    solver: &mut Solver,
    candidate_space: &str,
    target_free_variables: &[VariableId],
    options: &MaximalTrapSpacesOptions,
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
    let start_level = usize::from(!options.include_target);

    // For k = start_level..=free count: check with the assumption "at most k target-free
    // variables of T are fixed" (and at least one if the target is excluded). Note that
    // k = free_count admits every space, so after it finishes there is nothing left to
    // enumerate.
    for k in start_level..=target_free_variables.len() {
        if max_solutions.is_some_and(|limit| count >= limit) {
            break;
        }
        let level_start = Instant::now();
        info!("Maximal trap spaces: level_start level={k}");
        let mut level_checks = 0usize;
        let mut level_spaces = 0usize;
        let mut level_blockers = 0usize;
        let mut level_blocker_variables = 0usize;
        let mut level_witness_applications = 0usize;
        let mut level_witness_constants = 0usize;
        let mut level_any_witness_arguments = 0usize;
        let mut level_formula_terms = 0usize;

        let assumption = level_assumption(
            encoder,
            candidate_space,
            target_free_variables,
            k,
            options.include_target,
        );

        loop {
            if max_solutions.is_some_and(|limit| count >= limit) {
                break;
            }
            level_checks += 1;
            total_checks += 1;
            let Some(model) = solver.check_with_assumptions(&assumption)? else {
                break;
            };
            let space = decode_candidate_space(encoder, candidate_space, &model)?;
            callback(&space)?;
            count += 1;
            level_spaces += 1;

            if max_solutions.is_some_and(|limit| count >= limit) {
                break;
            }
            // If this blocker is identically `false` (e.g. the universal trap space), Z3
            // handles it and later checks are UNSAT; no special-case early stop is needed.
            let (blocker, stats) = mk_blocker_with_stats(
                encoder,
                trap_encoder,
                candidate_space,
                &space,
                options.witness_expansion_cutoff,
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
            "Maximal trap spaces: level_done level={k} checks={level_checks} spaces={level_spaces} blockers={level_blockers} blocker_variables={level_blocker_variables} witness_applications={level_witness_applications} witness_constants={level_witness_constants} any_witness_arguments={level_any_witness_arguments} formula_terms={level_formula_terms} elapsed_ms={}",
            level_start.elapsed().as_millis()
        );
    }

    info!(
        "Maximal trap spaces: done spaces={count} checks={total_checks} blockers={total_blockers} blocker_variables={total_blocker_variables} witness_applications={total_witness_applications} witness_constants={total_witness_constants} any_witness_arguments={total_any_witness_arguments} formula_terms={total_formula_terms}."
    );

    Ok(count)
}

/// The `(low, high)` bound atoms of `variable` in `space`.
fn candidate_bounds(encoder: &ProblemEncoder, space: &str, variable: VariableId) -> (Bool, Bool) {
    let space = encoder
        .problem
        .get_space(space)
        .expect("Correctness violation: Candidate space must exist.");
    let bound = |state: &str| {
        encoder
            .state_atom(state, variable)
            .as_bool()
            .expect("Correctness violation: Space bounds are Boolean.")
            .clone()
    };
    (bound(space.low()), bound(space.high()))
}

/// The concrete interval of a [`SpaceValue`].
fn value_bounds(value: SpaceValue) -> (bool, bool) {
    match value {
        SpaceValue::Zero => (false, false),
        SpaceValue::One => (true, true),
        SpaceValue::Any => (false, true),
    }
}

/// The Boolean formula `space == X` for a concrete space assignment `X`.
fn mk_space_eq(
    encoder: &ProblemEncoder,
    space: &str,
    assignment: &BTreeMap<VariableId, SpaceValue>,
) -> Bool {
    let mut terms = Vec::new();
    for (variable, value) in assignment {
        let (low, high) = candidate_bounds(encoder, space, *variable);
        let (expected_low, expected_high) = value_bounds(*value);
        terms.push(low.iff(Bool::from_bool(expected_low)));
        terms.push(high.iff(Bool::from_bool(expected_high)));
    }
    Bool::and(&terms)
}

/// The Boolean formula `space ⊆ X` for a concrete space assignment `X`.
fn mk_subspace(
    encoder: &ProblemEncoder,
    space: &str,
    assignment: &BTreeMap<VariableId, SpaceValue>,
) -> Bool {
    let mut terms = Vec::new();
    for (variable, value) in assignment {
        let (low, high) = candidate_bounds(encoder, space, *variable);
        let (x_low, x_high) = value_bounds(*value);
        // `[low, high] ⊆ [x_low, x_high]` iff `x_low <= low` and `high <= x_high`.
        terms.push(Bool::from_bool(x_low).implies(&low));
        terms.push(high.implies(Bool::from_bool(x_high)));
    }
    Bool::and(&terms)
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
/// [`MaximalTrapSpacesOptions::witness_expansion_cutoff`] non-monotonic `*` regulators (default 5),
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
    mk_not_trap_space_formula_with_cutoff(encoder, assignment, DEFAULT_WITNESS_EXPANSION_CUTOFF)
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
    let monotone_arguments = encoder.update_function_monotone_arguments(variable);
    if !is_uninterpreted && monotone_arguments.is_none_or(|it| it.is_empty()) {
        return None;
    }
    let count = regulators
        .iter()
        .enumerate()
        .filter(|(index, regulator)| {
            assignment[regulator] == SpaceValue::Any
                && !monotone_arguments.is_some_and(|it| it.contains_key(index))
        })
        .count();
    (count <= expansion_cutoff).then_some(count)
}

/// [`mk_not_trap_space_formula`] with an explicit witness-expansion cutoff (used by tests to
/// exercise both the expanded and the fresh-witness paths).
pub(crate) fn mk_not_trap_space_formula_with_cutoff(
    encoder: &dyn Encoder,
    assignment: &BTreeMap<VariableId, SpaceValue>,
    expansion_cutoff: usize,
) -> Bool {
    let mut violations = Vec::new();
    let mut witnesses: Vec<Bool> = Vec::new();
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

        if extreme_expansion_non_monotone_count(
            encoder,
            *variable,
            &regulators,
            assignment,
            expansion_cutoff,
        )
        .is_some()
        {
            // Expand the box to the extreme input points that can violate the required output.
            // With monotonicity, a violating input exists iff the worst-case extreme point
            // violates: the maximum point for required `0`, the minimum point for required `1`.
            // Non-monotonic `*` regulators are enumerated over both values. These applications
            // are reused between blockers, instead of creating fresh witness constants.
            let monotone_arguments = encoder.update_function_monotone_arguments(*variable);
            let mut inputs = vec![Vec::<Bool>::new()];
            for (index, regulator) in regulators.iter().enumerate() {
                let choices: Vec<Bool> = match assignment[regulator] {
                    SpaceValue::Zero => vec![Bool::from_bool(false)],
                    SpaceValue::One => vec![Bool::from_bool(true)],
                    SpaceValue::Any => match monotone_arguments.and_then(|it| it.get(&index)) {
                        // For required `0` check the maximum: positive -> 1, negative -> 0.
                        // For required `1` check the minimum: positive -> 0, negative -> 1.
                        Some(Monotonicity::Positive) => vec![Bool::from_bool(!required)],
                        Some(Monotonicity::Negative) => vec![Bool::from_bool(required)],
                        None => vec![Bool::from_bool(false), Bool::from_bool(true)],
                    },
                };
                let mut expanded = Vec::with_capacity(inputs.len() * choices.len());
                for input in &inputs {
                    for choice in &choices {
                        let mut next = input.clone();
                        next.push(choice.clone());
                        expanded.push(next);
                    }
                }
                inputs = expanded;
            }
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

        let mut args = Vec::new();
        for (index, regulator) in regulators.into_iter().enumerate() {
            let arg = match assignment[&regulator] {
                SpaceValue::Zero => Bool::from_bool(false),
                SpaceValue::One => Bool::from_bool(true),
                // For Boolean variables, any constant is inside the `*` interval.
                SpaceValue::Any => {
                    // Witnesses are shared by argument position across variables (see above).
                    while witnesses.len() <= index {
                        witnesses.push(Bool::fresh_const("__maximal_trap_space_witness"));
                    }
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
    Bool::or(&violations)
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

/// Size statistics of `¬TrapSpace(X)`, matching [`mk_not_trap_space_formula`].
fn witness_stats(
    encoder: &dyn Encoder,
    assignment: &BTreeMap<VariableId, SpaceValue>,
    expansion_cutoff: usize,
) -> WitnessStats {
    let mut witness_applications = 0usize;
    let mut witness_constants = 0usize;
    let mut any_witness_arguments = 0usize;
    for (variable, output_value) in assignment {
        if *output_value == SpaceValue::Any {
            continue;
        }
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
            witness_applications += 1usize << non_monotone_any;
            continue;
        }
        witness_applications += 1;
        for (index, regulator) in regulators.into_iter().enumerate() {
            if assignment[&regulator] == SpaceValue::Any {
                witness_constants = witness_constants.max(index + 1);
                any_witness_arguments += 1;
            }
        }
    }
    WitnessStats {
        witness_applications,
        witness_constants,
        any_witness_arguments,
    }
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
    /// Approximate number of leaf terms in the blocker: `T != X` (2 per variable),
    /// `T ⊆ X` (2 per variable), and the `¬TrapSpace(X)` application terms.
    formula_terms: usize,
}

/// The blocking formula added after finding the concrete space `X`:
/// `T != X ∧ (¬TrapSpace(X) ∨ ¬(T ⊆ X))`, with its size statistics.
fn mk_blocker_with_stats(
    encoder: &ProblemEncoder,
    trap_encoder: &dyn Encoder,
    candidate_space: &str,
    assignment: &BTreeMap<VariableId, SpaceValue>,
    expansion_cutoff: usize,
) -> (Bool, BlockerStats) {
    let not_exact = mk_space_eq(encoder, candidate_space, assignment).not();
    let not_subspace = mk_subspace(encoder, candidate_space, assignment).not();
    let not_trap =
        mk_not_trap_space_formula_with_cutoff(trap_encoder, assignment, expansion_cutoff);
    let witness = witness_stats(trap_encoder, assignment, expansion_cutoff);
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
