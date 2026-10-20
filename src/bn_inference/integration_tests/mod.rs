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

use crate::bn_inference::{InferenceProblem, InferenceProblemEncoder};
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
/// [`encode_test_exact`] instead.
fn for_each_monotonicity_encoding(
    mut test: impl FnMut(MonotonicityEncoding) -> Result<(), anyhow::Error>,
) -> Result<(), anyhow::Error> {
    for encoding in MONOTONICITY_ENCODINGS {
        test(encoding)
            .map_err(|err| anyhow::anyhow!("monotonicity encoding `{encoding:?}`: {err}"))?;
    }
    Ok(())
}

/// Test setup for the exact encoding.
///
/// All potential weighted constraints of the problem are set to `HARD` so the
/// solver will not optimize over them.
fn encode_test_exact(
    problem: InferenceProblem,
    propagate_observations: bool,
    encoding: MonotonicityEncoding,
) -> Result<(InferenceProblemEncoder, Solver), anyhow::Error> {
    InferenceProblemEncoder::encode(
        problem,
        propagate_observations,
        SoftConstraintStrategy::HARD,
        encoding,
        true,
    )
}

/// Test setup for the optimization encoding.
///
/// All potential weighted constraints of the problem are set to `ENFORCED` so the
/// solver will optimize over them.
fn encode_test_optimize(
    problem: InferenceProblem,
    propagate_observations: bool,
    encoding: MonotonicityEncoding,
) -> Result<(InferenceProblemEncoder, Solver), anyhow::Error> {
    InferenceProblemEncoder::encode(
        problem,
        propagate_observations,
        SoftConstraintStrategy::ENFORCED,
        encoding,
        true,
    )
}
