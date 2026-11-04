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

use crate::bn_inference::{BlockingAtom, EnumerationOptions, InferenceProblem, ProblemEncoder};
use crate::smt_solver::SoftConstraintStrategy;
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;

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
    prepare_exact_solver_with(problem, propagate_observations, encoding, None)
}

/// Same as [`prepare_solver_for_exact`], but the solver enumerates all solutions that differ
/// in the given `projection` (each [`Solver::check`] blocks the returned solution).
fn prepare_solver_for_enumeration(
    problem: InferenceProblem,
    propagate_observations: bool,
    encoding: MonotonicityEncoding,
    projection: &[BlockingAtom],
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
    )
}

/// Shared implementation of [`prepare_solver_for_exact`] and [`prepare_solver_for_enumeration`].
fn prepare_exact_solver_with(
    problem: InferenceProblem,
    propagate_observations: bool,
    encoding: MonotonicityEncoding,
    enumeration: Option<&EnumerationOptions>,
) -> Result<(ProblemEncoder, Solver), anyhow::Error> {
    let mut encoder = ProblemEncoder::prepare(problem, propagate_observations, encoding, true)?;
    anyhow::ensure!(
        encoder.check_sidecars()?,
        "sidecar checks must hold before into_solver"
    );
    let solver = encoder.into_solver(SoftConstraintStrategy::HARD, enumeration)?;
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
    let mut encoder = ProblemEncoder::prepare(problem, propagate_observations, encoding, true)?;
    anyhow::ensure!(
        encoder.check_sidecars()?,
        "sidecar checks must hold before into_solver"
    );
    let solver = encoder.into_solver(SoftConstraintStrategy::ENFORCED, None)?;
    Ok((encoder, solver))
}
