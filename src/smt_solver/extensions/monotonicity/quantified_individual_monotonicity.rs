use super::{
    FunctionMonotonicity, FunctionMonotonicityRegistry, Monotonicity, MonotonicityConstraint,
    MonotonicityExtension,
};
use crate::smt_solver::SolverExtension;
use crate::smt_solver::utils::{AstType, MapDynAst, TypedAst, extract_function_type_signature};
use z3::FuncDecl;
use z3::ast::{Bool, forall_const};

/// Monotonicity solver extension implementing the quantified aggregated strategy.
///
/// All monotonicity constraints have to be declared using `register_monotonicity` before pre-check.
///
/// Implements the following `SolverExtension` methods:
/// - `pre_check`: Generates quantified monotonicity formulas for each monotone argument of
///   each function.
#[derive(Debug)]
pub struct QuantifiedIndividualMonotonicity {
    // Responsible for storing and managing the function monotonicity specifications.
    registry: FunctionMonotonicityRegistry,
    // If true, use a simplified encoding for Boolean arguments; default should be true.
    pub optimize_boolean_quantifiers: bool,
}

impl QuantifiedIndividualMonotonicity {
    /// Create a list of quantified formulas that enforce monotonicity for every marked argument
    /// of a given function, one formula per monotone function argument.
    fn mk_monotonicity_constraints_per_function(
        optimize_boolean_quantifiers: bool,
        fn_monotonicity_data: &FunctionMonotonicity,
    ) -> anyhow::Result<Vec<Bool>> {
        fn_monotonicity_data
            .monotone_arguments()
            .iter()
            .map(|(&arg_index, &monotonicity)| {
                Self::mk_single_argument_constraint(
                    optimize_boolean_quantifiers,
                    fn_monotonicity_data.symbol(),
                    arg_index,
                    monotonicity,
                )
            })
            .collect()
    }

    /// Create a quantified formula that enforces monotonicity of one argument of a given function.
    fn mk_single_argument_constraint(
        optimize_boolean_quantifiers: bool,
        symbol: &FuncDecl,
        arg_index: usize,
        monotonicity: Monotonicity,
    ) -> anyhow::Result<Bool> {
        let is_positive = monotonicity == Monotonicity::Positive;

        let (domain, range) = extract_function_type_signature(symbol)?;

        // Quantified variables representing function arguments:
        let mut args: Vec<TypedAst> = domain
            .iter()
            .enumerate()
            .map(|(i, it)| it.new_const(format!("arg_{}", i)))
            .collect();

        if domain[arg_index] == AstType::Bool && optimize_boolean_quantifiers {
            // If the argument is a Bool, we can build a slightly more optimized encoding:
            // Positive: `forall args: f(args[i=0]) <= f(args[i=1])`
            // Negative: `forall args: f(args[i=0]) >= f(args[i=1])`

            args[arg_index] = AstType::Bool.new_value(0);
            let f_args_0 = TypedAst::cast_dynamic(range, symbol.apply(&args.iter().dyn_vec()));
            args[arg_index] = AstType::Bool.new_value(1);
            let f_args_1 = TypedAst::cast_dynamic(range, symbol.apply(&args.iter().dyn_vec()));

            let f_args_0_le_f_args_1 = if is_positive {
                f_args_0.le(&f_args_1)?
            } else {
                f_args_1.le(&f_args_0)?
            };

            args.remove(arg_index); // The constant value does not need to be quantified.
            Ok(forall_const(
                &args.iter().dyn_vec(),
                &[],
                &f_args_0_le_f_args_1,
            ))
        } else {
            // Otherwise, for `Int` values we are building this generic formula:
            // Positive: `forall args,y: (args[i] <= y) -> (f(args) <= f(args[i=y]))`
            // Negative: `forall args,y: (args[i] <= y) -> (f(args) >= f(args[i=y]))`

            let y = domain[arg_index].new_const("y");

            // A copy of `args` that will be used for quantification:
            let mut quantified_vars = Vec::new();
            quantified_vars.push(y.clone());
            quantified_vars.extend(args.clone());

            // args[i] <= y
            let args_i_le_y = args[arg_index].le(&y)?;

            let f_args = TypedAst::cast_dynamic(range, symbol.apply(&args.iter().dyn_vec()));
            args[arg_index] = y;
            let f_args_y = TypedAst::cast_dynamic(range, symbol.apply(&args.iter().dyn_vec()));

            // f(args) <= f(args[i=y]) (or swapped if not positive)
            let f_args_le_f_args_y = if is_positive {
                f_args.le(&f_args_y)?
            } else {
                f_args_y.le(&f_args)?
            };

            Ok(forall_const(
                &quantified_vars.iter().dyn_vec(),
                &[],
                &args_i_le_y.implies(&f_args_le_f_args_y),
            ))
        }
    }
}

impl Default for QuantifiedIndividualMonotonicity {
    fn default() -> Self {
        // Silence the z3 warning "WARNING: optimization with quantified constraints is not supported"
        super::silence_quantified_optimization_warning();
        QuantifiedIndividualMonotonicity {
            registry: FunctionMonotonicityRegistry::default(),
            optimize_boolean_quantifiers: true,
        }
    }
}

impl MonotonicityExtension for QuantifiedIndividualMonotonicity {
    fn register_monotonicity(&mut self, constraint: MonotonicityConstraint) -> anyhow::Result<()> {
        self.registry.register(constraint)
    }

    fn monotonicity_registry(&self) -> &FunctionMonotonicityRegistry {
        &self.registry
    }
}

impl SolverExtension for QuantifiedIndividualMonotonicity {
    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        if !self.registry.freeze() {
            return Ok(vec![]);
        }

        let optimize_boolean_quantifiers = self.optimize_boolean_quantifiers;
        let mut formulas = Vec::new();
        for constraint in self.registry.function_data() {
            formulas.extend(Self::mk_monotonicity_constraints_per_function(
                optimize_boolean_quantifiers,
                constraint,
            )?);
        }
        Ok(formulas)
    }
}

#[cfg(test)]
mod test {
    use super::QuantifiedIndividualMonotonicity;
    use crate::smt_solver::extensions::monotonicity::test_setup;

    #[test]
    fn test_simple_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_sat::<QuantifiedIndividualMonotonicity>()
    }

    #[test]
    fn test_simple_not_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_not_sat::<QuantifiedIndividualMonotonicity>()
    }
}
