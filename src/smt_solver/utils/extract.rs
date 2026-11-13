use super::{AstType, IntAtom, IntFunction, TypedAst};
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
pub fn decode_point_function<'a>(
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

#[cfg(test)]
mod test {
    use super::extract_function_applications;
    use z3::ast::{Bool, forall_const};
    use z3::{FuncDecl, Sort};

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
