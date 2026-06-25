use crate::bn_inference::constraints::{
    CmpOp, ComparedValue, ValueComparison, check_state_exists, check_variable_exists,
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
/// - `0` fixes both bounds to zero (`low = high = 0`).
/// - `1` fixes both bounds to one (`low = high = 1`).
/// - `*` requires the bounds to differ (`low != high`).
#[derive(InferenceConstraint, Debug, PartialEq, Eq, Clone, Hash)]
pub struct SpaceVariableBinding {
    low: String,
    high: String,
    variable: VariableId,
    allowed_values: Vec<SpaceLiteral>,
}

impl SpaceVariableBinding {
    pub fn new(
        low: &str,
        high: &str,
        variable: VariableId,
        allowed_values: Vec<SpaceLiteral>,
    ) -> Self {
        SpaceVariableBinding {
            low: low.to_string(),
            high: high.to_string(),
            variable,
            allowed_values,
        }
    }

    /// Create an assertion for a single allowed literal.
    fn mk_literal_assertion<SOLVER: AbstractSolver + 'static>(
        &self,
        encoder: &InferenceProblemEncoder<SOLVER>,
        literal: SpaceLiteral,
    ) -> Result<Bool, anyhow::Error> {
        match literal {
            SpaceLiteral::Zero => {
                let low_is_zero = ValueComparison::variable_assignment(&self.low, self.variable, 0);
                let high_is_zero =
                    ValueComparison::variable_assignment(&self.high, self.variable, 0);
                Ok(Bool::and(&[
                    low_is_zero.mk_assertion(encoder)?,
                    high_is_zero.mk_assertion(encoder)?,
                ]))
            }
            SpaceLiteral::One => {
                let low_is_one = ValueComparison::variable_assignment(&self.low, self.variable, 1);
                let high_is_one =
                    ValueComparison::variable_assignment(&self.high, self.variable, 1);
                Ok(Bool::and(&[
                    low_is_one.mk_assertion(encoder)?,
                    high_is_one.mk_assertion(encoder)?,
                ]))
            }
            SpaceLiteral::Any => ValueComparison::new(
                ComparedValue::VariableInState(self.low.clone(), self.variable),
                CmpOp::NotEqual,
                ComparedValue::VariableInState(self.high.clone(), self.variable),
            )
            .mk_assertion(encoder),
        }
    }
}

impl<SOLVER: AbstractSolver + 'static> SimpleInferenceConstraint<SOLVER> for SpaceVariableBinding {
    fn validate(&self, problem: &InferenceProblem<SOLVER>) -> Result<(), anyhow::Error> {
        if self.allowed_values.is_empty() {
            anyhow::bail!("Space variable binding must contain at least one literal.");
        }
        check_state_exists(problem, &self.low)?;
        check_state_exists(problem, &self.high)?;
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
