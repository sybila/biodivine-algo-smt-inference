use super::{Monotonicity, MonotonicityEncoding, build_monotonicity_extension};
use crate::smt_solver::{FunctionData, FunctionDataRegistry, SoftConstraintStrategy, Solver};
use std::rc::Rc;
use z3::ast::Bool;
use z3::{FuncDecl, Sort};

fn mk_f() -> FuncDecl {
    let bool_sort = Sort::bool();
    FuncDecl::new("f", &[&bool_sort, &bool_sort], &bool_sort)
}

/// A simple test solver with the `encoding` extension and no soft constraints,
/// where `f` is positive in `x0` and negative in `x1`.
fn mk_simple_test_solver(encoding: MonotonicityEncoding) -> anyhow::Result<Solver> {
    let mut f = FunctionData::new(mk_f(), vec![(0, 1), (0, 1)], (0, 1))?;
    f.set_monotonicity(0, Monotonicity::Positive)?;
    f.set_monotonicity(1, Monotonicity::Negative)?;

    let mut functions = FunctionDataRegistry::default();
    functions.declare(f)?;

    let extension = build_monotonicity_extension(encoding, Rc::new(functions), true);
    Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![extension])
}

pub(crate) fn assert_simple_sat(encoding: MonotonicityEncoding) -> anyhow::Result<()> {
    let tt = Bool::from_bool(true);
    let ff = Bool::from_bool(false);

    let mut solver = mk_simple_test_solver(encoding)?;

    let f_0_0 = mk_f().apply(&[&ff, &ff]);
    let f_1_1 = mk_f().apply(&[&tt, &tt]);

    // Monotone options: x0 & !x1, x0 | !x1, x0, !x1
    solver.assert(&f_0_0.ne(f_1_1))?;

    assert!(solver.check()?.is_some());
    Ok(())
}

pub(crate) fn assert_simple_not_sat(encoding: MonotonicityEncoding) -> anyhow::Result<()> {
    let tt = Bool::from_bool(true);
    let ff = Bool::from_bool(false);

    let mut solver = mk_simple_test_solver(encoding)?;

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
