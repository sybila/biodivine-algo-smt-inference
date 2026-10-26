use crate::smt_solver::QuietSegment;
use log::info;
use z3::SatResult;
use z3::ast::Bool;

/// An independent Z3 query run by [`super::InferenceProblemEncoder::check_sidecars`].
///
/// The query owns a formula and the SAT result that means the property holds:
/// [`Self::holds_if_unsat`] when the query is used to look for a counterexample,
/// [`Self::holds_if_sat`] when looking for a witness.
pub(crate) struct SidecarQuery {
    description: String,
    assertion: Bool,
    holds_when: SatResult,
}

impl SidecarQuery {
    /// Property holds if `assertion` has no model (no counterexample).
    pub(crate) fn holds_if_unsat(description: impl Into<String>, assertion: Bool) -> Self {
        Self {
            description: description.into(),
            assertion,
            holds_when: SatResult::Unsat,
        }
    }

    /// Property holds if `assertion` has a model (a witness exists).
    pub(crate) fn holds_if_sat(description: impl Into<String>, assertion: Bool) -> Self {
        Self {
            description: description.into(),
            assertion,
            holds_when: SatResult::Sat,
        }
    }

    /// Run this query in a fresh Z3 solver, independent of the main inference solver.
    ///
    /// Returns `Ok(true)` if the property holds, `Ok(false)` if it does not, and `Err`
    /// if Z3 returns [`SatResult::Unknown`].
    pub(crate) fn check(&self) -> Result<bool, anyhow::Error> {
        info!("Checking sidecar: {}.", self.description);

        // Run the query in a quiet segment to avoid spamming the log with Z3's verbose output.
        let quiet_segment = QuietSegment::begin();
        let solver = z3::Solver::new();
        solver.assert(&self.assertion);
        let result = solver.check();
        quiet_segment.end();

        match result {
            result if result == self.holds_when => Ok(true),
            SatResult::Unknown => {
                anyhow::bail!("Sidecar query `{}` returned UNKNOWN.", self.description)
            }
            _ => {
                info!("Sidecar mismatch: {}.", self.description);
                Ok(false)
            }
        }
    }
}
