//! Decoding of uninterpreted functions from a model.

use super::{
    IntAtom, IntFunction, TypedAst, extract_function_type_signature, model_eval_int_function,
};
use crate::smt_solver::FunctionData;
use std::collections::BTreeMap;
use z3::ast::{Ast, Dynamic};
use z3::{FuncDecl, Model};

/// Decode uninterpreted function from the points given by its `applications` in `model`:
/// each application becomes the point `args = values -> output`.
///
/// The result is not post-processed: no monotonicity extension (see
/// [`IntFunction::relax_monotone_arguments`]), no argument clamping, and no removal of the
/// default output level.
///
/// # Errors
///
/// Fails if `declaration` or one of the applications is not an `Int`/`Bool` function.
///
/// # Panics
///
/// The applications must be applications of `declaration`, and their arguments must
/// evaluate to constants in `model`.
fn decode_point_function<'a>(
    declaration: &FuncDecl,
    applications: impl IntoIterator<Item = &'a Dynamic>,
    model: &Model,
) -> Result<IntFunction, anyhow::Error> {
    let mut function = IntFunction {
        signature: extract_function_type_signature(declaration)?,
        terms: BTreeMap::new(),
    };

    for application in applications {
        debug_assert_eq!(
            application.decl().name(),
            declaration.name(),
            "Precondition violation: Application of another function."
        );
        let application = TypedAst::try_from(application.clone())?;
        let (args, output) = model_eval_int_function(&application, model);
        let args = args
            .into_iter()
            .enumerate()
            .map(|(i, val)| IntAtom::eq(i, val))
            .collect::<Vec<_>>();
        function.terms.entry(output).or_default().push(args);
    }
    function.remove_duplicates();
    Ok(function)
}

/// Decode the uninterpreted `function` from `model`, in three steps:
///
/// 1. the points given by its `applications` (each one is `(args = values) -> output`);
/// 2. their relaxation along the monotone arguments
///    ([`IntFunction::relax_monotone_arguments`]);
/// 3. the points forced by the specifications: each `up` / `down` variant ([`MonotoneFnSpec`])
///    whose output is a single value in `model` adds its input box at that level. A specification
///    whose input box is empty in `model` adds nothing. This step is **Boolean only**.
///
/// The result is not cleaned up for printing (no argument clamping, level `0` is kept).
///
/// **Assumption:** `model` is monotone at the applications, every specification has a non-empty
/// box and output interval in `model`, and `model` satisfies the application and consistency
/// lemmas of the `up` / `down` variants (those of the originals are not enough). Otherwise the
/// result can differ from `model` at an application, or violate a specification.
///
/// # Errors
///
/// Fails if `function` or one of the applications is not an `Int`/`Bool` function.
///
/// # Panics
///
/// The applications must be applications of `function`, and their arguments must evaluate to
/// constants in `model`.
///
/// [`MonotoneFnSpec`]: crate::smt_solver::MonotoneFnSpec
pub fn decode_function<'a>(
    function: &FunctionData,
    applications: impl IntoIterator<Item = &'a Dynamic>,
    model: &Model,
) -> Result<IntFunction, anyhow::Error> {
    let mut decoded = decode_point_function(function.symbol(), applications, model)?;
    // Only the application points are relaxed: the variants are already closed along the
    // monotone arguments.
    decoded.relax_monotone_arguments(function.monotone_arguments());

    // Boolean only: a function with `Int` arguments or output currently can't have specifications.
    for specification in function.specifications() {
        // A specification with an empty box holds for every function.
        let arguments = specification.original().eval_arguments(model);
        if arguments.iter().any(|(low, high)| low > high) {
            continue;
        }
        for variant in [specification.up(), specification.down()] {
            let (out_low, out_high) = variant.eval_output(model);
            // No point is forced if out_low != out_high (trivial boolean interval).
            if out_low != out_high {
                continue;
            }

            let cube = variant
                .eval_arguments(model)
                .iter()
                .enumerate()
                .filter(|(_, (low, high))| low == high)
                .map(|(i, (value, _))| IntAtom::eq(i, u32::from(*value)))
                .collect();
            let level = u32::from(out_low);
            decoded.terms.entry(level).or_default().push(cube);
        }
    }
    decoded.remove_duplicates();
    Ok(decoded)
}

#[cfg(test)]
mod test {
    use super::decode_function;
    use crate::smt_solver::utils::{IntAtom, IntFunction, Monotonicity};
    use crate::smt_solver::{FnSpec, FunctionData};
    use z3::ast::{Ast, Bool, Dynamic};
    use z3::{FuncDecl, SatResult, Solver, Sort};

    fn tt() -> Bool {
        Bool::from_bool(true)
    }

    fn ff() -> Bool {
        Bool::from_bool(false)
    }

    /// The data of a Boolean function `f` with `arity` arguments.
    fn mk_function_data(arity: usize) -> FunctionData {
        let bool_sort = Sort::bool();
        let f = FuncDecl::new("f", &vec![&bool_sort; arity], &bool_sort);
        FunctionData::new(f, vec![(0, 1); arity], (0, 1)).unwrap()
    }

    /// The application of `function` to constant arguments.
    fn apply(function: &FunctionData, args: &[bool]) -> Bool {
        let args = Vec::from_iter(args.iter().map(|it| Bool::from_bool(*it)));
        let args = Vec::from_iter(args.iter().map(|it| it as &dyn Ast));
        function.symbol().apply(&args).as_bool().unwrap()
    }

    /// Decode `function` from the given applications, in a model of `assertions`.
    fn decode(function: &FunctionData, applications: &[Bool], assertions: &[Bool]) -> IntFunction {
        let solver = Solver::new();
        for assertion in assertions {
            solver.assert(assertion);
        }
        assert_eq!(solver.check(), SatResult::Sat);
        let model = solver.get_model().unwrap();
        let applications = Vec::from_iter(applications.iter().cloned().map(Dynamic::from));
        decode_function(function, &applications, &model).unwrap()
    }

    #[test]
    fn decode_function_relaxes_application_points() {
        // `f` is positive in the first argument, so `f(0, 1) = 1` also gives `f(1, 1) = 1`.
        let mut f = mk_function_data(2);
        f.set_monotonicity(0, Monotonicity::Positive).unwrap();
        let f_01 = apply(&f, &[false, true]);

        let decoded = decode(&f, std::slice::from_ref(&f_01), std::slice::from_ref(&f_01));
        assert_eq!(decoded.evaluate(&[0, 1]), 1);
        assert_eq!(decoded.evaluate(&[1, 1]), 1);
        assert_eq!(decoded.evaluate(&[1, 0]), 0);
    }

    #[test]
    fn decode_function_adds_specification_points() {
        // The box `1*` with the output `1`, and the application `f(0, 0) = 0`.
        let mut f = mk_function_data(2);
        let spec = FnSpec::new(vec![(tt(), tt()), (ff(), tt())], (tt(), tt()));
        f.add_specification(spec).unwrap();
        let f_00 = apply(&f, &[false, false]);

        let decoded = decode(&f, std::slice::from_ref(&f_00), &[f_00.not()]);
        assert_eq!(decoded.terms[&1], vec![vec![IntAtom::eq(0, 1)]]);
        assert_eq!(decoded.evaluate(&[1, 0]), 1);
        assert_eq!(decoded.evaluate(&[1, 1]), 1);
        assert_eq!(decoded.evaluate(&[0, 1]), 0);

        // Nothing is added for the output `*`, or for an empty box (`low > high`).
        let mut f = mk_function_data(2);
        let any_output = FnSpec::new(vec![(tt(), tt()), (ff(), tt())], (ff(), tt()));
        let empty_box = FnSpec::new(vec![(tt(), ff()), (ff(), tt())], (tt(), tt()));
        f.add_specification(any_output).unwrap();
        f.add_specification(empty_box).unwrap();
        assert!(decode(&f, &[], &[]).terms.is_empty());

        // A function without arguments gets its output.
        let mut f = mk_function_data(0);
        f.add_specification(FnSpec::new(vec![], (tt(), tt())))
            .unwrap();
        assert_eq!(decode(&f, &[], &[]).evaluate(&[]), 1);
    }

    #[test]
    fn decode_function_uses_the_variants_of_monotone_arguments() {
        // `f` is positive in both arguments, so the output `1` on the box `01` holds on `*1`.
        let mut f = mk_function_data(2);
        f.set_monotonicity(0, Monotonicity::Positive).unwrap();
        f.set_monotonicity(1, Monotonicity::Positive).unwrap();
        let spec = FnSpec::new(vec![(ff(), ff()), (tt(), tt())], (tt(), tt()));
        f.add_specification(spec).unwrap();

        let decoded = decode(&f, &[], &[]);
        assert_eq!(decoded.terms[&1], vec![vec![IntAtom::eq(1, 1)]]);
        assert_eq!(decoded.evaluate(&[1, 1]), 1);
        assert_eq!(decoded.evaluate(&[1, 0]), 0);
    }
}
