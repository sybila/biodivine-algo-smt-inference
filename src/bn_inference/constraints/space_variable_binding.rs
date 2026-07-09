use crate::bn_inference::constraints::{
    ValueComparison, check_state_exists, check_variable_exists,
};
use crate::bn_inference::inference_problem::SpaceLiteral;
use crate::bn_inference::{InferenceProblem, InferenceProblemEncoder, SimpleInferenceConstraint};
use crate::smt_solver::AbstractSolver;
use biodivine_lib_param_bn::VariableId;
use macros::InferenceConstraint;
use z3::ast::Bool;

/// Constrains one variable within a [`crate::bn_inference::inference_problem::Space`] according to
/// one or more allowed literals. Multiple literals are combined with disjunction.
///
/// Currently, this option only supports boolean options:
/// - `0` fixes both bounds to zero (`low = high = 0`).
/// - `1` fixes both bounds to one (`low = high = 1`).
/// - `*` fixes the bounds to span both values (`low = 0`, `high = 1`).
///
/// This implementation also implicitly enforces that `low <= high` in the SMT encoding.
#[derive(InferenceConstraint, Debug, PartialEq, Eq, Clone, Hash)]
pub struct SpaceVariableBinding {
    space: String,
    variable: VariableId,
    allowed_values: Vec<SpaceLiteral>,
}

impl SpaceVariableBinding {
    pub fn new(space: &str, variable: VariableId, allowed_values: Vec<SpaceLiteral>) -> Self {
        SpaceVariableBinding {
            space: space.to_string(),
            variable,
            allowed_values,
        }
    }

    pub fn space(&self) -> &str {
        &self.space
    }

    pub fn variable(&self) -> VariableId {
        self.variable
    }

    /// If the allowed literals determine low/high bound values, return them as `(low, high)`.
    /// `None` in a position means that bound atom should remain unchanged.
    pub fn propagated_bounds(&self) -> (Option<u32>, Option<u32>) {
        let has_zero = self.allowed_values.contains(&SpaceLiteral::Zero);
        let has_one = self.allowed_values.contains(&SpaceLiteral::One);
        let has_any = self.allowed_values.contains(&SpaceLiteral::Any);

        // If a single literal is present, it determines both bounds.
        // If we have * and only one of 1/0 is present, one bound is determined.
        // If we have both 0 and 1 present, we can't determine the bounds.
        match (has_zero, has_one, has_any) {
            (true, false, false) => (Some(0), Some(0)),
            (false, true, false) => (Some(1), Some(1)),
            (false, false, true) => (Some(0), Some(1)),
            (true, false, true) => (Some(0), None),
            (false, true, true) => (None, Some(1)),
            _ => (None, None),
        }
    }

    /// Create an assertion for a single allowed literal.
    fn mk_literal_assertion<SOLVER: AbstractSolver + 'static>(
        &self,
        encoder: &InferenceProblemEncoder<SOLVER>,
        literal: SpaceLiteral,
    ) -> Result<Bool, anyhow::Error> {
        let space = encoder.problem.get_space(&self.space).unwrap();
        match literal {
            SpaceLiteral::Zero => {
                let low_is_zero =
                    ValueComparison::variable_assignment(space.low(), self.variable, 0);
                let high_is_zero =
                    ValueComparison::variable_assignment(space.high(), self.variable, 0);
                Ok(Bool::and(&[
                    low_is_zero.mk_assertion(encoder)?,
                    high_is_zero.mk_assertion(encoder)?,
                ]))
            }
            SpaceLiteral::One => {
                let low_is_one =
                    ValueComparison::variable_assignment(space.low(), self.variable, 1);
                let high_is_one =
                    ValueComparison::variable_assignment(space.high(), self.variable, 1);
                Ok(Bool::and(&[
                    low_is_one.mk_assertion(encoder)?,
                    high_is_one.mk_assertion(encoder)?,
                ]))
            }
            SpaceLiteral::Any => {
                let low_is_zero =
                    ValueComparison::variable_assignment(space.low(), self.variable, 0);
                let high_is_one =
                    ValueComparison::variable_assignment(space.high(), self.variable, 1);
                Ok(Bool::and(&[
                    low_is_zero.mk_assertion(encoder)?,
                    high_is_one.mk_assertion(encoder)?,
                ]))
            }
        }
    }
}

impl<SOLVER: AbstractSolver + 'static> SimpleInferenceConstraint<SOLVER> for SpaceVariableBinding {
    fn validate(&self, problem: &InferenceProblem<SOLVER>) -> Result<(), anyhow::Error> {
        if self.allowed_values.is_empty() {
            anyhow::bail!("Space variable binding must contain at least one literal.");
        }
        let space = problem
            .get_space(&self.space)
            .ok_or_else(|| anyhow::anyhow!("Space `{}` not found.", self.space))?;
        check_state_exists(problem, space.low())?;
        check_state_exists(problem, space.high())?;
        check_variable_exists(problem, self.variable)?;
        Ok(())
    }

    /// Create an assertion for the space variable binding. The assertion is a disjunction of assertions
    /// for each allowed literal.
    fn mk_assertion(
        &self,
        encoder: &InferenceProblemEncoder<SOLVER>,
    ) -> Result<Bool, anyhow::Error> {
        let alternatives = self
            .allowed_values
            .iter()
            .copied()
            .map(|literal| self.mk_literal_assertion(encoder, literal))
            .collect::<Result<Vec<_>, _>>()?;

        if alternatives.len() == 1 {
            Ok(alternatives[0].clone())
        } else {
            Ok(Bool::or(&alternatives))
        }
    }
}
