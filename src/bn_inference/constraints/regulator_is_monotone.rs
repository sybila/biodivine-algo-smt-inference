use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::constraints::{check_regulator_exists, check_variable_exists};
use crate::bn_inference::encoding::SidecarQuery;
use crate::bn_inference::{InferenceConstraint, InferenceProblem, InferenceProblemEncoder};
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::monotonicity::{MonotonicityConstraint, MonotonicityExtension};
use crate::smt_solver::utils::TypedAst;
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

    /// Build a sidecar query that the fully specified update is monotone in `regulator`.
    ///
    /// The query is unsat iff no counterexample exists (increasing the regulator never
    /// decreases the output, or vice versa for negative monotonicity).
    pub(crate) fn sidecar_query(
        &self,
        encoder: &InferenceProblemEncoder,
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
            format!(
                "fully specified: regulator `{}` is monotone (is_positive={}) in `{}`",
                self.regulator, self.is_positive, expression
            ),
            assertion,
        ))
    }

    /// Register this regulation with the monotonicity extension. Assumes an uninterpreted
    /// target; fully specified updates should be handled by [`Self::sidecar_query`].
    ///
    /// This is intended to be called from [`InferenceProblemEncoder::prepare`].
    pub(crate) fn register_monotonicity(
        &self,
        encoder: &InferenceProblemEncoder,
        monotonicity: &mut dyn MonotonicityExtension,
    ) -> Result<(), anyhow::Error> {
        info!(
            "Configuring: regulator `{:?}` is monotone (is_positive={}) in target `{:?}`.",
            self.regulator, self.is_positive, self.target
        );
        let argument_index = encoder.problem[self.target]
            .regulator_index(self.regulator)
            .unwrap_or_else(|| unreachable!()); // Must fail during validation.

        // `FuncDecl` is not `Clone`; reconstruct the same deterministic declaration.
        // TODO: This is a hack and should maybe be replaced once we have some typed update function structs.
        let UpdateFunctionDefinition::Uninterpreted(function) =
            UpdateFunctionDefinition::from_variable_data(&encoder.problem, self.target)
        else {
            unreachable!("prepare only calls this for uninterpreted targets")
        };
        let constraint = MonotonicityConstraint::new(function, argument_index, self.is_positive)?;
        monotonicity.register_monotonicity(constraint)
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
    /// and fully specified targets are checked by [`InferenceProblemEncoder::check_sidecars`].
    fn assert_self(
        &self,
        _encoder: &InferenceProblemEncoder,
        _solver: &mut Solver,
    ) -> Result<(), anyhow::Error> {
        Ok(())
    }
}
