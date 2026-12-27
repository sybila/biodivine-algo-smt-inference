use crate::bn_inference::constraints::{check_regulator_exists, check_variable_exists};
use crate::bn_inference::encoding::SidecarQuery;
use crate::bn_inference::{Encoder, InferenceConstraint, InferenceProblem, ProblemEncoder};
use crate::smt_solver::utils::TypedAst;
use crate::smt_solver::{FunctionDataRegistry, Solver};
use biodivine_lib_param_bn::{Monotonicity, RegulatoryGraph, VariableId};
use log::info;
use std::collections::HashMap;
use z3::ast::Bool;

#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub struct RegulatorIsMonotone {
    target: VariableId,
    regulator: VariableId,
    is_positive: bool,
}

impl RegulatorIsMonotone {
    pub fn new(target: VariableId, regulator: VariableId, is_positive: bool) -> Self {
        Self {
            target,
            regulator,
            is_positive,
        }
    }

    pub fn new_positive(target: VariableId, regulator: VariableId) -> Self {
        Self::new(target, regulator, true)
    }

    pub fn new_negative(target: VariableId, regulator: VariableId) -> Self {
        Self::new(target, regulator, false)
    }

    /// Read all monotonicity constraints from a given [`RegulatorIsMonotone`].
    pub fn read_from(psbn: &RegulatoryGraph) -> Vec<RegulatorIsMonotone> {
        psbn.regulations()
            .filter_map(|it| {
                it.get_monotonicity().map(|monotonicity| {
                    Self::new(
                        it.target,
                        it.regulator,
                        monotonicity == Monotonicity::Activation,
                    )
                })
            })
            .collect()
    }

    pub(crate) fn target(&self) -> VariableId {
        self.target
    }

    /// The argument index of `regulator` in the update function of `target`, if both exist.
    pub(crate) fn argument_index(&self, problem: &InferenceProblem) -> Option<usize> {
        problem
            .get_variable(self.target)?
            .regulator_index(self.regulator)
    }

    /// The monotonicity polarity as understood by the solver extensions.
    pub(crate) fn monotonicity(&self) -> crate::smt_solver::Monotonicity {
        if self.is_positive {
            crate::smt_solver::Monotonicity::Positive
        } else {
            crate::smt_solver::Monotonicity::Negative
        }
    }

    /// Build a sidecar query that the fully specified update is monotone in `regulator`.
    ///
    /// The query is unsat iff no counterexample exists (increasing the regulator never
    /// decreases the output, or vice versa for negative monotonicity).
    pub(crate) fn sidecar_query(
        &self,
        encoder: &ProblemEncoder,
    ) -> Result<SidecarQuery, anyhow::Error> {
        let expression = encoder
            .update_function(self.target)
            .as_fully_specified()
            .unwrap_or_else(|| {
                unreachable!("sidecar checks are only queued for fully specified targets")
            });

        // Under normal circumstances, this query should be very simple to check and should
        // not cause any major performance issues.

        // Note: If the regulators are ints, we consider them true iff they are non-zero.
        // Consequently, we can simply treat them as Boolean when performing this extra
        // solver check, because any non-zero value will produce the same truth value
        // in our fully specified expression.

        let target_data = &encoder.problem[self.target];
        let arg_prefix = "fully_specified_arg";

        let mut args = target_data
            .regulators_iter()
            .map(|reg| (reg, Bool::fresh_const(arg_prefix)))
            .collect::<HashMap<_, _>>();

        args.insert(self.regulator, Bool::from_bool(false));
        let low = TypedAst::from_fn_update(expression, &args);

        args.insert(self.regulator, Bool::from_bool(true));
        let high = TypedAst::from_fn_update(expression, &args);

        let assertion = if self.is_positive {
            // For positive monotonicity, we want to find a counter example
            // where `f(high) < f(low)` (increasing input decreases output).
            high.lt(&low)
        } else {
            low.lt(&high)
        }?;
        Ok(SidecarQuery::holds_if_unsat(
            format!("fully specified: {}", self.describe(&encoder.problem)),
            assertion,
        ))
    }

    /// A description for logs: "regulator `a` is monotone (positive) in the update function of
    /// `b`", with variable names.
    fn describe(&self, problem: &InferenceProblem) -> String {
        let sign = if self.is_positive {
            "positive"
        } else {
            "negative"
        };
        format!(
            "regulator `{}` is monotone ({sign}) in the update function of `{}`",
            problem[self.regulator].name, problem[self.target].name
        )
    }

    /// Mark the regulator as a monotone argument of the target's update function in
    /// `function_data`. Assumes an uninterpreted target; fully specified targets are checked by
    /// [`Self::sidecar_query`] instead (bypassing this registration of monotonicity).
    ///
    /// This is intended to be called from [`ProblemEncoder::prepare`].
    pub(crate) fn register_monotonicity(
        &self,
        encoder: &ProblemEncoder,
        function_data: &mut FunctionDataRegistry,
    ) -> Result<(), anyhow::Error> {
        info!("Configuring: {}.", self.describe(&encoder.problem));
        let argument_index = encoder.problem[self.target]
            .regulator_index(self.regulator)
            .unwrap_or_else(|| unreachable!()); // Must fail during validation.

        let name = encoder
            .update_function(self.target)
            .as_uninterpreted()
            .expect("prepare only calls this for uninterpreted targets")
            .name();
        let monotonicity = if self.is_positive {
            crate::smt_solver::Monotonicity::Positive
        } else {
            crate::smt_solver::Monotonicity::Negative
        };

        function_data
            .get_mut(&name)
            .expect("Correctness violation: Uninterpreted function must be declared.")
            .set_monotonicity(argument_index, monotonicity)
    }
}

impl InferenceConstraint for RegulatorIsMonotone {
    /// Ensure that `target` exists and it has the given `regulator`.
    fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        check_variable_exists(problem, self.target)?;
        check_regulator_exists(problem, self.target, self.regulator)?;
        Ok(())
    }

    /// Assert nothing: uninterpreted monotonicity is handled by the solver extensions,
    /// and fully specified targets are checked by [`ProblemEncoder::check_sidecars`].
    fn assert_self(
        &self,
        _encoder: &dyn Encoder,
        _solver: &mut Solver,
    ) -> Result<(), anyhow::Error> {
        Ok(())
    }
}
