use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::constraints::{check_regulator_exists, check_variable_exists};
use crate::bn_inference::{InferenceConstraint, InferenceProblem, InferenceProblemEncoder};
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::bounded_int::BoundedIntExtension;
use crate::smt_solver::utils::{AstType, TypedAst};
use anyhow::anyhow;
use biodivine_lib_param_bn::{RegulatoryGraph, VariableId};
use log::info;
use std::collections::HashMap;
use z3::SatResult;
use z3::ast::Bool;

#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub struct RegulatorIsEssential {
    target: VariableId,
    regulator: VariableId,
}

impl RegulatorIsEssential {
    pub fn new(target: VariableId, regulator: VariableId) -> Self {
        Self { target, regulator }
    }

    /// Read all essentiality constraints from a given [`RegulatoryGraph`].
    pub fn read_from(psbn: &RegulatoryGraph) -> Vec<RegulatorIsEssential> {
        psbn.regulations()
            .filter(|it| it.is_observable())
            .map(|it| Self::new(it.target, it.regulator))
            .collect()
    }

    /// Deterministic names for the auxiliary atoms used to encode essentiality (left side).
    fn arg_name(&self, arg_index: usize) -> String {
        format!(
            "essential_{}_{}_arg{}",
            self.target.to_index(),
            self.regulator.to_index(),
            arg_index
        )
    }

    /// Deterministic name for the auxiliary atoms used to encode essentiality (right side).
    fn prime_name(&self) -> String {
        format!(
            "essential_{}_{}_prime",
            self.target.to_index(),
            self.regulator.to_index()
        )
    }

    /// Create the auxiliary atom for the argument of the target function (left side).
    fn mk_arg_atom(&self, encoder: &InferenceProblemEncoder, arg_index: usize) -> TypedAst {
        let regulators: Vec<_> = encoder.problem[self.target].regulators_iter().collect();
        let reg = regulators[arg_index];
        encoder.problem[reg]
            .ast_type()
            .new_const(self.arg_name(arg_index))
    }

    /// Create the auxiliary atom for the regulator of the target function (right side).
    fn mk_prime_atom(&self, encoder: &InferenceProblemEncoder) -> TypedAst {
        encoder.problem[self.regulator]
            .ast_type()
            .new_const(self.prime_name())
    }

    pub(crate) fn target(&self) -> VariableId {
        self.target
    }

    /// Check essentiality of a fully specified update function with a sidecar Z3 query.
    /// Called from [`InferenceProblemEncoder::prepare`] when the target is fully specified.
    ///
    /// Errors when the essentiality check fails.
    /// Panics when the target is not fully specified.
    pub(crate) fn check_fully_specified(
        &self,
        encoder: &InferenceProblemEncoder,
    ) -> Result<(), anyhow::Error> {
        info!(
            "Checking fully specified: regulator `{:?}` is essential in target `{:?}`.",
            self.regulator, self.target
        );
        let expression = encoder
            .update_function(self.target)
            .as_fully_specified()
            .unwrap_or_else(|| unreachable!("prepare only calls this for fully specified targets"));

        // Under normal circumstances, this query should be very simple to check and should
        // not cause any major performance issues. Subsequently, there is no need to add
        // additional assertions to the main query.

        // Note (1): If the regulators are ints, we consider them true iff they are non-zero.
        // Consequently, we can simply treat them as Boolean when performing this extra
        // solver check, because any non-zero value will produce the same truth value
        // in our fully specified expression.

        // Note (2): Technically, this check is not necessary. The property could be
        // embedded into the main solver query. However, this (a) simplifies the main query
        // when possible and (b) makes the error path consistent with monotonicity errors,
        // failing during encoding if the fully specified expression is inconsistent.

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

        let assertion = low.eq(&high)?.not();

        // Make a new solver, add the assertion, and check that it is satisfiable,
        // i.e., there is an input where flipping the regulator causes a change in output.
        let solver = z3::Solver::new();
        solver.assert(assertion);

        match solver.check() {
            SatResult::Sat => Ok(()),
            SatResult::Unknown => {
                unreachable!("Essentiality of fully specified expression is always decidable.")
            }
            SatResult::Unsat => Err(anyhow!(
                "Essentiality mismatch for regulator `{}` in `{}`",
                self.regulator,
                expression
            )),
        }
    }

    /// Declare domains for this constraint's auxiliary `Int` atoms. Assumes an uninterpreted
    /// target; fully specified updates are handled by [`Self::check_fully_specified`] instead
    /// (do not need registration for new auxiliary atoms).
    ///
    /// This is intended to be called from [`InferenceProblemEncoder::prepare`].
    pub(crate) fn declare_auxiliary_ints(
        &self,
        encoder: &InferenceProblemEncoder,
        bounded_int_ext: &mut BoundedIntExtension,
    ) -> Result<(), anyhow::Error> {
        info!(
            "Configuring: regulator `{:?}` is essential in target `{:?}`.",
            self.regulator, self.target
        );
        let target_data = &encoder.problem[self.target];

        for (i, reg) in target_data.regulators_iter().enumerate() {
            let reg_data = &encoder.problem[reg];
            if reg_data.is_int() {
                let atom = self.mk_arg_atom(encoder, i);
                bounded_int_ext.declare_int(&atom.as_dyn_ref().decl(), Some(reg_data.domain))?;
            }
        }

        let regulator_data = &encoder.problem[self.regulator];
        if regulator_data.is_int() {
            let prime = self.mk_prime_atom(encoder);
            bounded_int_ext.declare_int(&prime.as_dyn_ref().decl(), Some(regulator_data.domain))?;
        }

        Ok(())
    }
}

impl InferenceConstraint for RegulatorIsEssential {
    /// Ensure that `target` exists and it has the given `regulator`.
    fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        check_variable_exists(problem, self.target)?;
        check_regulator_exists(problem, self.target, self.regulator)?;
        Ok(())
    }

    fn assert_self(
        &self,
        encoder: &InferenceProblemEncoder,
        solver: &mut Solver,
    ) -> Result<(), anyhow::Error> {
        // Fully specified targets are checked beforehand via [`Self::check_fully_specified`].
        if matches!(
            encoder.update_function(self.target),
            UpdateFunctionDefinition::FullySpecified(_)
        ) {
            return Ok(());
        }

        let target_data = &encoder.problem[self.target];
        let regulator_data = &encoder.problem[self.regulator];
        let argument_index = encoder.problem[self.target]
            .regulator_index(self.regulator)
            .unwrap_or_else(|| unreachable!()); // Must fail during validation.

        let mut args: Vec<TypedAst> = (0..target_data.regulators.len())
            .map(|i| self.mk_arg_atom(encoder, i))
            .collect();

        if regulator_data.ast_type() == AstType::Bool {
            // For Boolean arguments, we can simplify the constraint creation process because
            // we know the argument can only be 0/1. This avoids two free variables.

            // Assert that `update(args[i=0]) != update(args[i=1]])`.
            args[argument_index] = AstType::Bool.new_value(0);
            let call_args = encoder.mk_update_function_call(self.target, &args);
            args[argument_index] = AstType::Bool.new_value(1);
            let call_args_prime = encoder.mk_update_function_call(self.target, &args);
            solver.assert(&call_args.eq(&call_args_prime)?.not())?;
            return Ok(());
        }

        // Assert that `update(args) != update(args[i=i_prime]])`.
        let call_args = encoder.mk_update_function_call(self.target, &args);
        args[argument_index] = self.mk_prime_atom(encoder);
        let call_args_prime = encoder.mk_update_function_call(self.target, &args);
        solver.assert(&call_args.eq(&call_args_prime)?.not())?;

        Ok(())
    }
}
