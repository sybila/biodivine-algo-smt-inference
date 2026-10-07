use crate::smt_solver::extensions::monotonicity::{
    FunctionMonotonicity, Monotonicity, MonotonicityConstraint, MonotonicityExtension,
};
use anyhow::bail;
use biodivine_algo_smt_inference::deprecated::smt_solver::extract_function_type_signature;
use biodivine_algo_smt_inference::deprecated::smt_solver::typed_ast::{
    AstType, MapDynAst, TypedAst,
};
use biodivine_algo_smt_inference::smt_solver::SolverExtension;
use std::collections::BTreeMap;
use z3::FuncDecl;
use z3::ast::{Bool, forall_const};

#[derive(Debug)]
pub struct QuantifiedIndividualMonotonicity {
    // List of all monotonicity constraints that should be applied.
    constraints: BTreeMap<String, FunctionMonotonicity>,
    // If true, use a simplified encoding for Boolean arguments; default should be true.
    pub optimize_boolean_quantifiers: bool,
    // Indicates that constraints have been applied and adding new ones is no longer possible.
    applied: bool,
}

impl QuantifiedIndividualMonotonicity {
    /// Create quantified formulas that enforce every marked argument of a constraint,
    /// one formula per monotone function argument.
    fn mk_monotonicity_constraints_per_function(
        &self,
        constraint: &FunctionMonotonicity,
    ) -> anyhow::Result<Vec<Bool>> {
        constraint
            .monotone_arguments()
            .iter()
            .map(|(&arg_index, &monotonicity)| {
                self.mk_single_argument_constraint(constraint.symbol(), arg_index, monotonicity)
            })
            .collect()
    }

    /// Create a quantified formula that enforces monotonicity of one argument.
    fn mk_single_argument_constraint(
        &self,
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

        if domain[arg_index] == AstType::Bool && self.optimize_boolean_quantifiers {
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
        QuantifiedIndividualMonotonicity {
            constraints: BTreeMap::new(),
            optimize_boolean_quantifiers: true,
            applied: false,
        }
    }
}

impl MonotonicityExtension for QuantifiedIndividualMonotonicity {
    fn register_monotonicity(&mut self, constraint: MonotonicityConstraint) -> anyhow::Result<()> {
        if self.applied {
            bail!("Monotonicity constraint has already been applied; Can't register new ones");
        }

        let name = constraint.name().to_string();
        let arg_index = constraint.arg_index();
        let monotonicity = constraint.monotonicity();
        if !self.constraints.contains_key(&name) {
            self.constraints.insert(
                name.clone(),
                FunctionMonotonicity::new_unmarked(constraint.into_symbol())?,
            );
        }
        self.constraints
            .get_mut(&name)
            .expect("monotonicity spec must exist after insert")
            .set_monotonicity(arg_index, monotonicity)?;
        Ok(())
    }
}

impl SolverExtension for QuantifiedIndividualMonotonicity {
    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        if self.applied {
            // If already applied, don't do anything.
            return Ok(vec![]);
        };

        self.applied = true;

        let mut formulas = Vec::new();
        for constraint in self.constraints.values() {
            formulas.extend(self.mk_monotonicity_constraints_per_function(constraint)?);
        }
        Ok(formulas)
    }
}

#[cfg(test)]
mod test {
    use crate::smt_solver::extensions::monotonicity::{
        MonotonicityConstraint, MonotonicityExtension, QuantifiedIndividualMonotonicity,
    };
    use crate::smt_solver::{SoftConstraintStrategy, Solver};
    use z3::ast::Bool;
    use z3::{FuncDecl, Sort};

    #[test]
    fn test_simple_sat() -> anyhow::Result<()> {
        fn mk_f() -> FuncDecl {
            let bool_sort = Sort::bool();
            FuncDecl::new("f", &[&bool_sort, &bool_sort], &bool_sort)
        }

        let tt = Bool::from_bool(true);
        let ff = Bool::from_bool(false);

        let mut extension = QuantifiedIndividualMonotonicity::default();
        extension.register_monotonicity(MonotonicityConstraint::new(mk_f(), 0, true)?)?;
        extension.register_monotonicity(MonotonicityConstraint::new(mk_f(), 1, false)?)?;

        let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![Box::new(extension)]);

        let f_0_0 = mk_f().apply(&[&ff, &ff]);
        let f_1_1 = mk_f().apply(&[&tt, &tt]);

        // Monotone options: x0 & !x1, x0 | !x1, x0, !x1
        solver.assert(&f_0_0.ne(f_1_1))?;

        assert!(solver.check()?.is_some());
        Ok(())
    }

    #[test]
    fn test_simple_not_sat() -> anyhow::Result<()> {
        fn mk_f() -> FuncDecl {
            let bool_sort = Sort::bool();
            FuncDecl::new("f", &[&bool_sort, &bool_sort], &bool_sort)
        }

        let tt = Bool::from_bool(true);
        let ff = Bool::from_bool(false);

        let mut extension = QuantifiedIndividualMonotonicity::default();
        extension.register_monotonicity(MonotonicityConstraint::new(mk_f(), 0, true)?)?;
        extension.register_monotonicity(MonotonicityConstraint::new(mk_f(), 1, false)?)?;

        let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![Box::new(extension)]);

        let f_0_0 = mk_f().apply(&[&ff, &ff]);
        let f_1_0 = mk_f().apply(&[&tt, &ff]);
        let f_0_1 = mk_f().apply(&[&ff, &tt]);
        let f_1_1 = mk_f().apply(&[&tt, &tt]);

        // Without monotonicity, this is satisfied by, for example, |, but with monotonicity,
        // there is no valid option.
        solver.assert(&f_0_0.ne(f_1_1))?;
        solver.assert(&f_0_0.ne(f_0_1))?;
        solver.assert(&f_0_0.ne(f_1_0))?;

        let model = solver.check()?;
        assert!(model.is_none(), "Model: {model:?}");
        Ok(())
    }
}
