// Hopefully, we'll be able to add more tests later on. For now, this is just a few simple
// test cases to make sure the latest features work as expected.

/// Simple tests that verify exact, fully specified networks have the claimed properties.
mod exact_networks;

/// Simple example tests of partially specified networks.
mod partially_specified;

/// Test that fully specified expressions inside partially specified networks work as intended.
mod fully_specified;

/// Test basic properties of enumeration / iteration.
mod iteration;

/// Test fixed and inferred perturbation values.
mod perturbations;

/// `all_fixed_points` properties: parsing, and CEGAR solutions checked by an explicit oracle.
mod all_fixed_points;

/// Spaces and trap spaces: an exhaustive check of every reported network, variable bindings,
/// projections, and rejected inputs.
mod trap_spaces;

/// Space position relations: exhaustive encoding tests, parsing, and composition with trap
/// spaces and maximal trap space enumeration.
mod space_relations;

/// The legacy JSON annotations `#! fix` and `#! trap`.
mod legacy_annotations;

/// Extremal (maximal and minimal) trap space enumeration: oracle tests and the
/// `¬TrapSpace(X)` helper tests.
mod extremal_trap_spaces;

use crate::bn_inference::{BlockingAtom, EnumerationOptions, InferenceProblem, ProblemEncoder};
use crate::smt_solver::SoftConstraintStrategy;
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use biodivine_lib_param_bn::{BooleanNetwork, ModelAnnotation};

const MONOTONICITY_ENCODINGS: [MonotonicityEncoding; 4] = [
    MonotonicityEncoding::InstantiatedEager,
    MonotonicityEncoding::InstantiatedLazy,
    MonotonicityEncoding::QuantifiedIndividual,
    MonotonicityEncoding::QuantifiedAggregated,
];

/// Run `test` once per [`MonotonicityEncoding`]. Enumeration tests should keep using
/// [`prepare_solver_for_exact`] instead.
fn for_each_monotonicity_encoding(
    mut test: impl FnMut(MonotonicityEncoding) -> Result<(), anyhow::Error>,
) -> Result<(), anyhow::Error> {
    for encoding in MONOTONICITY_ENCODINGS {
        test(encoding)
            .map_err(|err| anyhow::anyhow!("monotonicity encoding `{encoding:?}`: {err}"))?;
    }
    Ok(())
}

/// A failed sidecar check stays failed, and `into_solver` refuses to build.
fn assert_sidecars_block_solver(mut encoder: ProblemEncoder) -> Result<(), anyhow::Error> {
    anyhow::ensure!(
        !encoder.check_sidecars()?,
        "expected a failed sidecar check"
    );
    anyhow::ensure!(
        !encoder.check_sidecars()?,
        "a failed sidecar check must stay failed"
    );
    let Err(err) = encoder.into_solver(SoftConstraintStrategy::HARD, None) else {
        anyhow::bail!("into_solver must reject a failed sidecar check");
    };
    anyhow::ensure!(
        err.to_string().contains("sidecar checks to succeed"),
        "{err}"
    );
    Ok(())
}

/// Test setup for the exact encoding. That is, prepare the encoder, run the sidecar checks,
/// and assert the constraints into the solver.
///
/// If you want to run the sidecar checks manually, you can do so by creating encoder manually
/// and calling `encoder.check_sidecars()`.
///
/// All potential weighted constraints of the problem are set to `HARD` so the
/// solver will not optimize over them.
fn prepare_solver_for_exact(
    problem: InferenceProblem,
    propagate_observations: bool,
    encoding: MonotonicityEncoding,
) -> Result<(ProblemEncoder, Solver), anyhow::Error> {
    prepare_exact_solver_with(
        problem,
        propagate_observations,
        encoding,
        None,
        SoftConstraintStrategy::HARD,
    )
}

/// Same as [`prepare_solver_for_exact`], but the solver enumerates all solutions that differ
/// in the given `projection` (each [`Solver::check`] blocks the returned solution).
fn prepare_solver_for_enumeration(
    problem: InferenceProblem,
    propagate_observations: bool,
    encoding: MonotonicityEncoding,
    projection: &[BlockingAtom],
) -> Result<(ProblemEncoder, Solver), anyhow::Error> {
    prepare_solver_for_enumeration_with(
        problem,
        propagate_observations,
        encoding,
        projection,
        SoftConstraintStrategy::HARD,
    )
}

/// Same as [`prepare_solver_for_enumeration`], with the given soft-constraint `strategy`.
fn prepare_solver_for_enumeration_with(
    problem: InferenceProblem,
    propagate_observations: bool,
    encoding: MonotonicityEncoding,
    projection: &[BlockingAtom],
    strategy: SoftConstraintStrategy,
) -> Result<(ProblemEncoder, Solver), anyhow::Error> {
    let enumeration = EnumerationOptions {
        projection: projection.to_vec(),
        ..Default::default()
    };
    prepare_exact_solver_with(
        problem,
        propagate_observations,
        encoding,
        Some(&enumeration),
        strategy,
    )
}

/// Shared implementation of [`prepare_solver_for_exact`] and [`prepare_solver_for_enumeration`].
fn prepare_exact_solver_with(
    problem: InferenceProblem,
    propagate_observations: bool,
    encoding: MonotonicityEncoding,
    enumeration: Option<&EnumerationOptions>,
    strategy: SoftConstraintStrategy,
) -> Result<(ProblemEncoder, Solver), anyhow::Error> {
    let mut encoder = ProblemEncoder::prepare(
        problem,
        propagate_observations,
        encoding,
        true,
        crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY,
    )?;
    anyhow::ensure!(
        encoder.check_sidecars()?,
        "sidecar checks must hold before into_solver"
    );
    let solver = encoder.into_solver(strategy, enumeration)?;
    Ok((encoder, solver))
}

/// Test setup for the optimization encoding. That is, prepare the encoder, run the sidecar checks,
/// and assert the constraints into the solver.
///
/// If you want to run the sidecar checks manually, you can do so by creating encoder manually
/// and calling `encoder.check_sidecars()`.
///
/// All potential weighted constraints of the problem are set to `ENFORCED` so the
/// solver will optimize over them.
fn prepare_solver_for_optimize(
    problem: InferenceProblem,
    propagate_observations: bool,
    encoding: MonotonicityEncoding,
) -> Result<(ProblemEncoder, Solver), anyhow::Error> {
    let mut encoder = ProblemEncoder::prepare(
        problem,
        propagate_observations,
        encoding,
        true,
        crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY,
    )?;
    anyhow::ensure!(
        encoder.check_sidecars()?,
        "sidecar checks must hold before into_solver"
    );
    let solver = encoder.into_solver(SoftConstraintStrategy::ENFORCED, None)?;
    Ok((encoder, solver))
}

/// Build a problem like the CLI does: domains from `#! variable : X : max_value : n`, all
/// constraints read without weights.
pub(super) fn problem_from_aeon(model: &str) -> Result<InferenceProblem, anyhow::Error> {
    problem_from_aeon_with(model, false)
}

/// Same as [`problem_from_aeon`], optionally reading weights (as the CLI does).
pub(super) fn problem_from_aeon_with(
    model: &str,
    weights: bool,
) -> Result<InferenceProblem, anyhow::Error> {
    let psbn = BooleanNetwork::try_from(model).map_err(anyhow::Error::msg)?;
    let annotation = ModelAnnotation::from_model_string(model);
    let mut problem = InferenceProblem::new();
    for var in psbn.variables() {
        let name = psbn.get_variable_name(var);
        let max = annotation
            .get_value(&["variable", name, "max_value"])
            .map_or(Ok(1), |it| it.parse::<u32>())?;
        problem.declare_variable(name, (0, max));
    }
    problem.initialize_regulations(psbn.as_graph())?;
    problem.initialize_update_expressions(&psbn)?;
    problem.initialize_regulation_constraints(psbn.as_graph())?;
    if weights {
        problem.initialize_constraints_and_weights(&psbn, &annotation)?;
    } else {
        problem.initialize_constraints(&psbn, &annotation)?;
    }
    Ok(problem)
}
