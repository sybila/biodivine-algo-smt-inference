use crate::bn_inference::constraints::{check_space_exists, check_state_exists};
use crate::bn_inference::inference_problem::Space;
use crate::bn_inference::{InferenceProblem, InferenceProblemEncoder, SimpleInferenceConstraint};
use crate::smt_solver::AbstractSolver;
use macros::InferenceConstraint;
use z3::ast::Bool;

/// A simple constraint which enforces that the given space is non-empty, i.e., that internally `low` is less
/// than or equal to `high`.
///
/// Naturally, space and both of its internal states must exist in the related [`InferenceProblem`].
#[derive(InferenceConstraint, Debug, PartialEq, Eq, Clone, Hash)]
pub struct SpaceIsNonEmpty {
    space: Space,
}

impl SpaceIsNonEmpty {
    pub fn new(space: Space) -> Self {
        SpaceIsNonEmpty { space }
    }
}

impl<SOLVER: AbstractSolver + 'static> SimpleInferenceConstraint<SOLVER> for SpaceIsNonEmpty {
    fn validate(&self, problem: &InferenceProblem<SOLVER>) -> Result<(), anyhow::Error> {
        check_space_exists(problem, self.space.name())?;
        check_state_exists(problem, self.space.low())?;
        check_state_exists(problem, self.space.high())?;
        Ok(())
    }

    fn mk_assertion(
        &self,
        encoder: &InferenceProblemEncoder<SOLVER>,
    ) -> Result<Bool, anyhow::Error> {
        let comparisons = encoder
            .problem
            .variables()
            .map(|var| {
                let low_atom = encoder.state_atom(self.space.low(), var);
                let high_atom = encoder.state_atom(self.space.high(), var);
                low_atom.le(high_atom)
            })
            .collect::<Result<Vec<_>, _>>()?;

        Ok(Bool::and(&comparisons))
    }
}
