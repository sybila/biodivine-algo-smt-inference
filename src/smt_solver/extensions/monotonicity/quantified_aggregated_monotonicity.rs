use crate::smt_solver::extensions::monotonicity::{
    FunctionMonotonicity, Monotonicity, MonotonicityConstraint, MonotonicityExtension,
};
use anyhow::bail;
use biodivine_algo_smt_inference::deprecated::smt_solver::extract_function_type_signature;
use biodivine_algo_smt_inference::deprecated::smt_solver::typed_ast::TypedAst;
use biodivine_algo_smt_inference::smt_solver::SolverExtension;
use std::collections::BTreeMap;
use z3::ast::{Bool, forall_const};

#[derive(Debug)]
pub struct QuantifiedAggregatedMonotonicity {
    // List of all monotonicity constraints that should be applied.
    fn_monotonicity_data: BTreeMap<String, FunctionMonotonicity>,
    // If true, use a simplified encoding for Boolean arguments; default should be true.
    pub optimize_boolean_quantifiers: bool,
    // Indicates that constraints have been applied and adding new ones is no longer possible.
    applied: bool,
}

impl QuantifiedAggregatedMonotonicity {
    /// Create quantified formulas that enforce every marked argument of a constraint,
    /// one formula per monotone function argument.
    fn mk_monotonicity_constraint_for_function(
        &self,
        fn_monotonicity: &FunctionMonotonicity,
    ) -> anyhow::Result<Bool> {
        let symbol = fn_monotonicity.symbol();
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
        let monotonicity = fn_monotonicity.monotone_arguments();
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

impl Default for QuantifiedAggregatedMonotonicity {
    fn default() -> Self {
        QuantifiedAggregatedMonotonicity {
            fn_monotonicity_data: BTreeMap::new(),
            optimize_boolean_quantifiers: true,
            applied: false,
        }
    }
}

impl MonotonicityExtension for QuantifiedAggregatedMonotonicity {
    fn register_monotonicity(&mut self, constraint: MonotonicityConstraint) -> anyhow::Result<()> {
        if self.applied {
            bail!("Monotonicity constraint has already been applied; Can't register new ones");
        }

        let name = constraint.name().to_string();
        let arg_index = constraint.arg_index();
        let monotonicity = constraint.monotonicity();
        if !self.fn_monotonicity_data.contains_key(&name) {
            self.fn_monotonicity_data.insert(
                name.clone(),
                FunctionMonotonicity::new_unmarked(constraint.into_symbol())?,
            );
        }
        self.fn_monotonicity_data
            .get_mut(&name)
            .expect("monotonicity spec must exist after insert")
            .set_monotonicity(arg_index, monotonicity)?;
        Ok(())
    }
}

impl SolverExtension for QuantifiedAggregatedMonotonicity {
    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        if self.applied {
            // If already applied, don't do anything.
            return Ok(vec![]);
        };

        self.applied = true;

        let mut formulas = Vec::new();
        for fn_monotonicity in self.fn_monotonicity_data.values() {
            formulas.push(self.mk_monotonicity_constraint_for_function(fn_monotonicity)?);
        }
        Ok(formulas)
    }
}

#[cfg(test)]
mod test {
    use crate::smt_solver::extensions::monotonicity::{
        MonotonicityConstraint, MonotonicityExtension, QuantifiedAggregatedMonotonicity,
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

        let mut extension = QuantifiedAggregatedMonotonicity::default();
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

        let mut extension = QuantifiedAggregatedMonotonicity::default();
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
