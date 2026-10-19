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
use crate::smt_solver::extensions::monotonicity::QuantifiedIndividualMonotonicity;

/// Default (exact-style) encoding used in integration tests: wrap+ENFORCED with individual
/// quantified monotonicity, matching the old `QuantifiedMonotoneSolver::new(..., true)`.
///
/// TODO: Only uses the QuantifiedIndividualMonotonicity for now.
fn encode_test_exact(
    problem: InferenceProblem,
    propagate_observations: bool,
) -> Result<(InferenceProblemEncoder, Solver), anyhow::Error> {
    InferenceProblemEncoder::encode(
        problem,
        propagate_observations,
        SoftConstraintStrategy::HARD,
        Box::new(QuantifiedIndividualMonotonicity::default()),
    )
}

/// Weighted/optimization encoding: `ENFORCED` so soft constraints actually optimize.
///
/// TODO: Only uses the QuantifiedIndividualMonotonicity for now.
fn encode_test_optimize(
    problem: InferenceProblem,
    propagate_observations: bool,
) -> Result<(InferenceProblemEncoder, Solver), anyhow::Error> {
    InferenceProblemEncoder::encode(
        problem,
        propagate_observations,
        SoftConstraintStrategy::ENFORCED,
        Box::new(QuantifiedIndividualMonotonicity::default()),
    )
}
