//! Specialization of formulas to one concrete candidate network.
//!
//! A CEGAR extension builds its property formulas once, over the uninterpreted update functions
//! and free counterexample atoms. To check a candidate, [`specialize_formula`] replaces the functions
//! with the candidate's decoded ones, which leaves a query over the counterexample atoms only.

use super::{IntFunction, TypedAst};
use anyhow::bail;
use std::collections::{BTreeMap, HashMap};
use z3::ast::{Ast, Bool, Dynamic};
use z3::{DeclKind, FuncDecl};

/// Rebuild `term` bottom-up, replacing each uninterpreted application (including zero-arity
/// ones) for which `replace` returns `Some`. `replace` receives the already rewritten
/// arguments. Shared subterms are rewritten once, and a node is only rebuilt (through
/// `decl().apply(..)`) when one of its children changed.
///
/// Fails on quantifiers and bound variables, which are not applications.
fn rewrite_applications(
    term: &Dynamic,
    replace: &mut impl FnMut(&FuncDecl, &[Dynamic]) -> Option<Dynamic>,
) -> Result<Dynamic, anyhow::Error> {
    let mut cache = HashMap::new();
    rewrite_cached(term, replace, &mut cache)
}

/// Internal implementation of `rewrite_applications` with a cache.
fn rewrite_cached(
    term: &Dynamic,
    replace: &mut impl FnMut(&FuncDecl, &[Dynamic]) -> Option<Dynamic>,
    cache: &mut HashMap<Dynamic, Dynamic>,
) -> Result<Dynamic, anyhow::Error> {
    if let Some(rewritten) = cache.get(term) {
        return Ok(rewritten.clone());
    }
    if !term.is_app() {
        bail!("Cannot rewrite `{term}`: quantifiers and bound variables are not supported.");
    }

    let children = term.children();
    let rewritten_children = children
        .iter()
        .map(|child| rewrite_cached(child, replace, cache))
        .collect::<Result<Vec<_>, _>>()?;

    let decl = term.decl();
    let replacement = if decl.kind() == DeclKind::Uninterpreted {
        replace(&decl, &rewritten_children)
    } else {
        None
    };
    let rewritten = match replacement {
        Some(replacement) => {
            debug_assert_eq!(
                replacement.sort_kind(),
                term.sort_kind(),
                "Precondition violation: Replacement of `{term}` changes its sort."
            );
            replacement
        }
        None if rewritten_children == children => term.clone(),
        None => {
            let args = rewritten_children
                .iter()
                .map(|it| it as &dyn Ast)
                .collect::<Vec<_>>();
            decl.apply(&args)
        }
    };

    cache.insert(term.clone(), rewritten.clone());
    Ok(rewritten)
}

/// Specialize `formula` to one candidate: substitute the `constants` (pairs of a constant and
/// its value, e.g. perturbation selectors and inferred atoms with their model values), and
/// replace every application of a function named in `functions` (e.g. the decoded update
/// functions) by that function, see [`IntFunction::to_typed_ast`]. Other uninterpreted symbols,
/// such as free counterexample atoms, are kept.
///
/// # Errors
///
/// Fails if `formula` contains quantifiers.
pub fn specialize_formula(
    formula: &Bool,
    functions: &BTreeMap<String, IntFunction>,
    constants: &[(Dynamic, Dynamic)],
) -> Result<Bool, anyhow::Error> {
    let substitutions = constants
        .iter()
        .map(|(constant, value)| (constant, value))
        .collect::<Vec<_>>();
    let substituted = formula.substitute(&substitutions);

    let rewritten = rewrite_applications(&Dynamic::from_ast(&substituted), &mut |decl, args| {
        let function = functions.get(&decl.name())?;
        let args = args
            .iter()
            .map(|arg| {
                TypedAst::try_from(arg.clone())
                    .expect("Correctness violation: Update function arguments are Int/Bool.")
            })
            .collect::<Vec<_>>();
        Some(function.to_typed_ast(&args).into())
    })?;
    Ok(rewritten
        .as_bool()
        .expect("Correctness violation: Rewriting preserves the sort."))
}

#[cfg(test)]
mod test {
    use super::{rewrite_applications, specialize_formula};
    use crate::smt_solver::utils::{AstType, CmpOp, IntAtom, IntFunction};
    use std::collections::BTreeMap;
    use z3::ast::{Ast, Bool, Dynamic, Int};
    use z3::{FuncDecl, SatResult, Sort};

    /// `formula` holds in every model (checked by Z3).
    fn assert_valid(formula: &Bool) {
        let solver = z3::Solver::new();
        solver.assert(formula.not());
        assert_eq!(solver.check(), SatResult::Unsat, "Not valid: {formula}");
    }

    // Rebuilding through `decl().apply(..)` must preserve the built-in operators our
    // constraints produce: Boolean connectives, `=`, `distinct`, `ite`, Int comparisons and
    // arithmetic, numerals, and nested and zero-arity uninterpreted applications.
    #[test]
    fn rewrite_preserves_builtin_operators() -> anyhow::Result<()> {
        let int = Sort::int();
        let boolean = Sort::bool();
        let f = FuncDecl::new("rewrite_f", &[&int, &boolean], &int);
        let g = FuncDecl::new("rewrite_g", &[&int], &boolean);
        let c = FuncDecl::new("rewrite_c", &[], &boolean); // a source variable
        let x = Int::new_const("rewrite_x");
        let y = Int::new_const("rewrite_y");
        let p = Bool::new_const("rewrite_p");

        let build = |f: &dyn Fn(&Int, &Bool) -> Int, g: &dyn Fn(&Int) -> Bool, c: &Bool| {
            let fx = f(&x, &g(&y));
            Bool::and(&[
                Bool::or(&[g(&fx), p.not(), c.clone()]),
                fx.eq(p.ite(&(&x + Int::from_u64(1)), &y)),
                fx.le(Int::from_u64(2)) ^ fx.ge(&y),
                Int::distinct(&[x.clone(), fx.clone(), Int::from_u64(3)]),
                c.implies(f(&y, &p).lt(&x)),
            ])
        };
        let uf = |a: &Int, b: &Bool| f.apply(&[a, b]).as_int().unwrap();
        let ug = |a: &Int| g.apply(&[a]).as_bool().unwrap();
        let uc = c.apply(&[]).as_bool().unwrap();
        let formula = Dynamic::from_ast(&build(&uf, &ug, &uc));

        // Nothing to replace: the very same node comes back.
        assert_eq!(rewrite_applications(&formula, &mut |_, _| None)?, formula);

        // Replace `f(a, b)` by `ite(b, a, 0)`, `g(a)` by `a >= 1`, and `c` by `false`.
        let rewritten =
            rewrite_applications(&formula, &mut |decl, args| match decl.name().as_str() {
                "rewrite_f" => {
                    let (a, b) = (args[0].as_int()?, args[1].as_bool()?);
                    Some(b.ite(&a, &Int::from_u64(0)).into())
                }
                "rewrite_g" => Some(args[0].as_int()?.ge(Int::from_u64(1)).into()),
                "rewrite_c" => Some(Bool::from_bool(false).into()),
                _ => None,
            })?;
        let rf = |a: &Int, b: &Bool| b.ite(a, &Int::from_u64(0));
        let rg = |a: &Int| a.ge(Int::from_u64(1));
        let expected = build(&rf, &rg, &Bool::from_bool(false));
        assert_valid(&rewritten.as_bool().unwrap().eq(&expected));
        Ok(())
    }

    /// Reference semantics: the highest level with a matching clause, else `0`.
    fn evaluate(function: &IntFunction, point: &[u32]) -> u32 {
        let matches = |atom: &IntAtom| match atom.op {
            CmpOp::LE => point[atom.arg_index] <= atom.val,
            CmpOp::GE => point[atom.arg_index] >= atom.val,
            CmpOp::EQ => point[atom.arg_index] == atom.val,
        };
        function
            .terms
            .iter()
            .rev()
            .find(|(_, clauses)| clauses.iter().any(|clause| clause.iter().all(matches)))
            .map_or(0, |(level, _)| *level)
    }

    // `to_typed_ast` agrees with the reference semantics on every point, for an `Int` output
    // over a Boolean and an `Int` argument, including overlapping levels, an empty
    // (tautological) clause, and explicit level-0 terms.
    #[test]
    fn to_typed_ast_matches_highest_level_semantics() {
        let function = IntFunction {
            signature: (vec![AstType::Bool, AstType::Int], AstType::Int),
            terms: BTreeMap::from([
                (0, vec![vec![IntAtom::eq(0, 1)]]),
                (1, vec![vec![IntAtom::le(1, 0)], vec![IntAtom::eq(0, 0)]]),
                (2, vec![vec![IntAtom::ge(0, 1), IntAtom::ge(1, 2)]]),
            ]),
        };
        let constant = IntFunction {
            signature: (vec![AstType::Bool, AstType::Int], AstType::Int),
            terms: BTreeMap::from([(1, vec![vec![]])]),
        };
        for function in [function, constant] {
            for a in 0..=1 {
                for b in 0..=2 {
                    let args = [AstType::Bool.new_value(a), AstType::Int.new_value(b)];
                    let value = Dynamic::from(function.to_typed_ast(&args)).simplify();
                    let expected = u64::from(evaluate(&function, &[a, b]));
                    assert_eq!(value.as_int().and_then(|it| it.as_u64()), Some(expected));
                }
            }
        }
    }

    // `specialize_formula` substitutes constants and replaces the selected functions, including a
    // zero-arity one, while keeping the other symbols (here the free atom `x`).
    #[test]
    fn specialize_formula_replaces_functions_and_constants() -> anyhow::Result<()> {
        let boolean = Sort::bool();
        let f = FuncDecl::new("specialize_f", &[&boolean], &boolean);
        let c = FuncDecl::new("specialize_c", &[], &boolean);
        let x = Bool::new_const("specialize_x");
        let s = Bool::new_const("specialize_s");
        let fx = f.apply(&[&x]).as_bool().unwrap();
        let uc = c.apply(&[]).as_bool().unwrap();
        // `ite(s, true, f(x)) = x & c`, as a perturbation candidate would produce.
        let formula = s
            .ite(&Bool::from_bool(true), &fx)
            .eq(Bool::and(&[x.clone(), uc]));

        // `f(x) = !x`, `c = true`, and the selector `s` is off.
        let not = IntFunction {
            signature: (vec![AstType::Bool], AstType::Bool),
            terms: BTreeMap::from([(1, vec![vec![IntAtom::eq(0, 0)]])]),
        };
        let top = IntFunction {
            signature: (vec![], AstType::Bool),
            terms: BTreeMap::from([(1, vec![vec![]])]),
        };
        let functions = BTreeMap::from([(f.name(), not), (c.name(), top)]);
        let constants = [(
            Dynamic::from_ast(&s),
            Dynamic::from_ast(&Bool::from_bool(false)),
        )];
        let specialized = specialize_formula(&formula, &functions, &constants)?;

        // `!x = x` is unsatisfiable.
        assert_valid(&specialized.not());
        assert_valid(&specialized.eq(x.not().eq(&x)));
        Ok(())
    }
}
