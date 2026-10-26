use super::{MonotonicityConstraint, MonotonicityExtension};
use crate::smt_solver::{SoftConstraintStrategy, Solver};
use z3::ast::Bool;
use z3::{FuncDecl, Sort};

fn mk_f() -> FuncDecl {
    let bool_sort = Sort::bool();
    FuncDecl::new("f", &[&bool_sort, &bool_sort], &bool_sort)
}

pub(crate) fn assert_simple_sat<E>() -> anyhow::Result<()>
where
    E: MonotonicityExtension + Default + 'static,
{
    let tt = Bool::from_bool(true);
    let ff = Bool::from_bool(false);

    let mut extension = E::default();
    extension.register_monotonicity(MonotonicityConstraint::new(mk_f(), 0, true)?)?;
    extension.register_monotonicity(MonotonicityConstraint::new(mk_f(), 1, false)?)?;

    let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![Box::new(extension)])?;

    let f_0_0 = mk_f().apply(&[&ff, &ff]);
    let f_1_1 = mk_f().apply(&[&tt, &tt]);

    // Monotone options: x0 & !x1, x0 | !x1, x0, !x1
    solver.assert(&f_0_0.ne(f_1_1))?;

    assert!(solver.check()?.is_some());
    Ok(())
}

pub(crate) fn assert_simple_not_sat<E>() -> anyhow::Result<()>
where
    E: MonotonicityExtension + Default + 'static,
{
    let tt = Bool::from_bool(true);
    let ff = Bool::from_bool(false);

    let mut extension = E::default();
    extension.register_monotonicity(MonotonicityConstraint::new(mk_f(), 0, true)?)?;
    extension.register_monotonicity(MonotonicityConstraint::new(mk_f(), 1, false)?)?;

    let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![Box::new(extension)])?;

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
