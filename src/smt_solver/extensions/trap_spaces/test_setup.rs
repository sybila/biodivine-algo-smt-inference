use super::build_trap_space_extension;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use crate::smt_solver::utils::Monotonicity;
use crate::smt_solver::{
    FnSpec, FunctionData, FunctionDataRegistry, SoftConstraintStrategy, Solver,
};
use std::rc::Rc;
use z3::ast::Bool;
use z3::{FuncDecl, Sort};

pub(crate) fn mk_f() -> FuncDecl {
    FuncDecl::new("f", &[&Sort::bool()], &Sort::bool())
}

/// The data of `f(x)`, positive in `x`, with the given specifications (each a constant input `x`
/// and a constant output).
pub(crate) fn mk_function_data(specifications: &[(bool, bool)]) -> anyhow::Result<FunctionData> {
    let mut data = FunctionData::new(mk_f(), vec![(0, 1)], (0, 1))?;
    data.set_monotonicity(0, Monotonicity::Positive)?;

    for (input, output) in specifications {
        let (input, output) = (Bool::from_bool(*input), Bool::from_bool(*output));
        data.add_specification(FnSpec::new(
            vec![(input.clone(), input)],
            (output.clone(), output),
        ))?;
    }
    Ok(data)
}

/// A solver with the `encoding` trap-space extension for `f` (see [`mk_function_data`]).
pub(crate) fn mk_test_solver(
    encoding: MonotonicityEncoding,
    specifications: &[(bool, bool)],
) -> anyhow::Result<Solver> {
    let mut functions = FunctionDataRegistry::default();
    functions.declare(mk_function_data(specifications)?)?;

    let extension = build_trap_space_extension(encoding, Rc::new(functions));
    Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![extension])
}

/// "`f(0) = 1`" and `f` positive, so its `up` variant forces `f(1) = 1` as well.
pub(crate) fn assert_specification_lemmas_use_the_variants(
    encoding: MonotonicityEncoding,
) -> anyhow::Result<()> {
    let mut solver = mk_test_solver(encoding, &[(false, true)])?;
    let f_1 = mk_f().apply(&[&Bool::from_bool(true)]).as_bool().unwrap();
    solver.assert(&f_1.not())?;
    assert!(solver.check()?.is_none());
    Ok(())
}

/// "`f(0) = 1`" and "`f(1) = 0`" contradict a positive `f`, without any application. Either one
/// alone is satisfiable.
pub(crate) fn assert_consistency_lemmas_reject_conflicting_specifications(
    encoding: MonotonicityEncoding,
) -> anyhow::Result<()> {
    let mut solver = mk_test_solver(encoding, &[(false, true), (true, false)])?;
    assert!(solver.check()?.is_none());

    let mut solver = mk_test_solver(encoding, &[(false, true)])?;
    assert!(solver.check()?.is_some());
    Ok(())
}
