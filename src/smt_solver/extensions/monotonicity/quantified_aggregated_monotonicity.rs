use super::{Monotonicity, MonotonicityExtension};
use crate::smt_solver::extensions::silence_quantified_optimization_warning;
use crate::smt_solver::utils::{TypedAst, extract_function_type_signature};
use crate::smt_solver::{FunctionData, FunctionDataRegistry, SolverExtension};
use log::info;
use std::rc::Rc;
use z3::ast::{Bool, forall_const};

/// Monotonicity solver extension implementing the quantified aggregated strategy.
///
/// Enforces the monotonicity of arguments declared in its [`FunctionDataRegistry`].
///
/// Implements the following `SolverExtension` methods:
/// - `pre_check`: Generates one quantified monotonicity formula for each function that has
///   at least one registered monotonic argument.
#[derive(Debug)]
pub struct QuantifiedAggregatedMonotonicity {
    /// The functions with their monotone arguments.
    function_data: Rc<FunctionDataRegistry>,
    /// Whether the formulas were already generated (in the first pre-check).
    generated: bool,
}

impl QuantifiedAggregatedMonotonicity {
    pub fn new(function_data: Rc<FunctionDataRegistry>) -> Self {
        // Silence the z3 warning "WARNING: optimization with quantified constraints is not supported"
        silence_quantified_optimization_warning();

        QuantifiedAggregatedMonotonicity {
            function_data,
            generated: false,
        }
    }

    /// Create one quantified formula that enforces monotonicity for all marked arguments of
    /// a given function at once.
    fn mk_monotonicity_constraint_for_function(
        fn_monotonicity_data: &FunctionData,
    ) -> anyhow::Result<Bool> {
        let symbol = fn_monotonicity_data.symbol();
        let (domain, range) = extract_function_type_signature(symbol)?;

        // Two sets of quantified variables representing function arguments:
        let args: Vec<(TypedAst, TypedAst)> = domain
            .iter()
            .enumerate()
            .map(|(i, it)| {
                (
                    it.new_const(format!("arg_x_{}", i)),
                    it.new_const(format!("arg_y_{}", i)),
                )
            })
            .collect();

        // Require that x <= y (for positively monotone), x >= y (for negatively monotone),
        // and x == y (for unrestricted).
        let monotonicity = fn_monotonicity_data.monotone_arguments();
        let assumptions = args
            .iter()
            .enumerate()
            .map(|(i, (x, y))| match monotonicity.get(&i) {
                None => x.eq(y),
                Some(Monotonicity::Positive) => x.le(y),
                Some(Monotonicity::Negative) => y.le(x),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let assumption = Bool::and(&assumptions);

        let x_args = args.iter().map(|(x, _)| x.as_dyn_ref()).collect::<Vec<_>>();
        let f_x = TypedAst::cast_dynamic(range, symbol.apply(&x_args));

        let y_args = args.iter().map(|(_, y)| y.as_dyn_ref()).collect::<Vec<_>>();
        let f_y = TypedAst::cast_dynamic(range, symbol.apply(&y_args));

        let mut quantified_vars = Vec::new();
        quantified_vars.extend(x_args);
        quantified_vars.extend(y_args);

        Ok(forall_const(
            &quantified_vars,
            &[],
            &assumption.implies(&f_x.le(&f_y)?),
        ))
    }
}

impl MonotonicityExtension for QuantifiedAggregatedMonotonicity {}

impl SolverExtension for QuantifiedAggregatedMonotonicity {
    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        // Skip if the formulas were already generated (in the first pre-check).
        if self.generated {
            return Ok(vec![]);
        }
        self.generated = true;

        let mut formulas = Vec::new();
        for fn_monotonicity_data in self.function_data.monotone_functions() {
            formulas.push(Self::mk_monotonicity_constraint_for_function(
                fn_monotonicity_data,
            )?);
        }
        info!(
            "Monotonicity: {} quantified formula(s) asserted.",
            formulas.len()
        );
        Ok(formulas)
    }
}

#[cfg(test)]
mod test {
    use crate::smt_solver::extensions::monotonicity::{MonotonicityEncoding, test_setup};

    #[test]
    fn test_simple_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_sat(MonotonicityEncoding::QuantifiedAggregated)
    }

    #[test]
    fn test_simple_not_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_not_sat(MonotonicityEncoding::QuantifiedAggregated)
    }
}
