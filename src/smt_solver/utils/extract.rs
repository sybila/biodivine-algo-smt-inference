use super::{AstType, IntAtom, IntFunction, TypedAst};
use crate::smt_solver::FunctionData;
use anyhow::anyhow;
use linked_hash_set::LinkedHashSet;
use std::collections::{BTreeMap, HashSet};
use z3::ast::{Ast, Bool, Dynamic, Int};
use z3::{DeclKind, FuncDecl, Model};

/// Extract all uninterpreted function applications within unquantified formulas (any
/// usage inside quantifiers is ignored). The expression
/// is only allowed to use `Int` and `Bool` functions.
///
/// Note that this also returns all occurring constants (including state constants),
/// not just update functions, as these are zero-arity function applications.
///
/// Quantified subformulas are skipped because `is_app()` is false for `forall`/`exists`.
pub fn extract_function_applications(fml: &Bool) -> LinkedHashSet<Dynamic> {
    let mut todo = vec![Dynamic::from_ast(fml)];
    let mut results: LinkedHashSet<Dynamic> = LinkedHashSet::new();
    let mut seen: HashSet<Dynamic> = HashSet::new();

    while let Some(expr) = todo.pop() {
        // Only descend into applications. In particular, quantified formulas are skipped.
        if expr.is_app() {
            for child in expr.children() {
                if seen.insert(child.clone()) {
                    todo.push(child);
                }
            }
        }

        // Check if the expression is a non-trivial uninterpreted function application, and if so,
        // save it. Note that constants are also valid function applications (with 0 arguments).
        if expr.is_app() && expr.decl().kind() == DeclKind::Uninterpreted {
            results.insert(expr);
        }
    }

    results
}

/// Extract all uninterpreted function usages (including zero-arity constants) of type `Int`
/// within unquantified formulas (any usage inside quantifiers is ignored).
///
/// Note that this also returns all state constants, not just update functions.
pub fn extract_int_functions(fml: &Bool) -> LinkedHashSet<Int> {
    extract_function_applications(fml)
        .iter()
        .filter_map(|it| it.as_int())
        .collect()
}

/// Extract all usages of a specific uninterpreted function.
///
/// Due to API limitations, the functions are considered equal if they share the same name.
pub fn extract_specific_function_applications(
    fml: &Bool,
    declaration: &FuncDecl,
) -> LinkedHashSet<Dynamic> {
    extract_function_applications(fml)
        .into_iter()
        // `FuncDecl` does not implement `Eq`, but this should be acceptable for now...
        .filter(|it| it.decl().name() == declaration.name())
        .collect()
}

/// Extract the type signature of the given `function`, assuming it only has [`AstType`] arguments
/// and output.
pub fn extract_function_type_signature(
    function: &FuncDecl,
) -> Result<(Vec<AstType>, AstType), anyhow::Error> {
    let args = (0..function.arity())
        .map(|i| AstType::try_from(function.domain(i).unwrap()))
        .collect::<Result<Vec<_>, anyhow::Error>>()
        .map_err(|err| {
            anyhow!(
                "Function {:?} has invalid argument type ({}).",
                function,
                err
            )
        })?;
    let out = AstType::try_from(function.range())
        .map_err(|err| anyhow!("Function {:?} has invalid return type ({}).", function, err))?;
    Ok((args, out))
}

/// The value of the Boolean `formula` in `model` (with model completion).
///
/// # Panics
///
/// Fails if `formula` does not evaluate to a Boolean constant (it is from another context).
pub fn model_eval_bool(formula: &Bool, model: &Model) -> bool {
    model
        .eval(formula, true)
        .and_then(|it| it.as_bool())
        .expect("Correctness violation: Formula does not evaluate to a Boolean.")
}

/// Assume the given expression is a function application with `Int`/`Bool` arguments.
/// Evaluate the arguments of this function application and the function itself.
///
/// # Panics
///
/// Fails if the arguments of the expression are not correctly typed or if they do not
/// evaluate to constant values.
pub fn model_eval_int_function(expr: &TypedAst, model: &Model) -> (Vec<u32>, u32) {
    let args = expr
        .typed_children()
        .expect("Precondition violation: Invalid child expressions.")
        .iter()
        .map(|child| {
            child
                .eval_as_constant(model)
                .expect("Precondition violation: Argument AST does not evaluate to a constant.")
        })
        .collect::<Vec<_>>();

    let output = expr
        .eval_as_constant(model)
        .expect("Precondition violation: AST does not evaluate to a constant.");
    (args, output)
}

/// Unique applications of selected uninterpreted functions, grouped by function name
/// (functions are identified by name, as in [`extract_specific_function_applications`]).
///
/// The keys select the functions; [`collect_function_applications`] only adds applications
/// of functions that already have a key. Within one function, applications keep the order
/// in which they were first collected.
pub type FunctionApplications = BTreeMap<String, LinkedHashSet<Dynamic>>;

/// Add the unquantified applications of the functions selected by `applications` (see
/// [`FunctionApplications`]) that occur in `formula`. Applications that are already
/// present are skipped.
///
/// This can scan a whole list of assertions at once (call it for each of them), or collect
/// applications incrementally as assertions arrive.
///
// TODO: A syntactic occurrence is not always a point the decoded model depends on.
//       Dead `ite` branches of candidate perturbations, otherwise unconstrained state or
//       perturbation atoms, unsatisfied soft constraints, and extension lemmas/bounds can
//       mention `f` without pinning it, so [`decode_point_function`] can print an arbitrary
//       completion. A relevance filter needs the model, so it belongs between collecting and
//       decoding, not here. Substituting the candidate perturbation selectors and simplifying
//       would help for explicit `ite`s, but is not a general relevance test. See also the note
//       on `ProblemEncoder::state_atoms`.
pub fn collect_function_applications(formula: &Bool, applications: &mut FunctionApplications) {
    for application in extract_function_applications(formula) {
        if let Some(collected) = applications.get_mut(&application.decl().name()) {
            collected.insert_if_absent(application);
        }
    }
}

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
/// **Assumption:** `model` is monotone at the applications and satisfies the application and
/// consistency lemmas of the specifications. Otherwise the result can differ from `model` at an
/// application, or violate a specification.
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

            let clause = variant
                .eval_arguments(model)
                .iter()
                .enumerate()
                .filter(|(_, (low, high))| low == high)
                .map(|(i, (value, _))| IntAtom::eq(i, u32::from(*value)))
                .collect();
            let level = u32::from(out_low);
            decoded.terms.entry(level).or_default().push(clause);
        }
    }
    decoded.remove_duplicates();
    Ok(decoded)
}

#[cfg(test)]
mod test {
    use super::{decode_function, extract_function_applications};
    use crate::smt_solver::utils::{IntAtom, IntFunction, Monotonicity};
    use crate::smt_solver::{FnSpec, FunctionData};
    use z3::ast::{Ast, Bool, Dynamic, forall_const};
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

    // `is_app()` is false on quantified formulas, so uninterpreted applications inside
    // `forall` must not be collected (lemmas and decoding rely on this).
    #[test]
    fn extract_function_applications_ignores_quantified_subformulas() {
        let bool_sort = Sort::bool();
        let f = FuncDecl::new("f", &[&bool_sort], &bool_sort);

        let x = Bool::fresh_const("x");
        let fx = f.apply(&[&x]).as_bool().expect("f returns Bool");
        let quantified = forall_const(&[&x], &[], &fx);
        assert!(extract_function_applications(&quantified).is_empty());

        let tt = Bool::from_bool(true);
        let f_true = f.apply(&[&tt]).as_bool().expect("f returns Bool");
        assert_eq!(extract_function_applications(&f_true).len(), 1);
    }
}
