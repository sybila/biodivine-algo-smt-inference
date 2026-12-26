//! Integration tests for [`Solver::check_with_assumptions`]: assumptions are temporary, while
//! extension lemmas and enumeration blocking clauses are permanent.

use biodivine_algo_smt_inference::smt_solver::extensions::projection_enumeration::{
    ProjectionEnumeration, ProjectionTerm,
};
use biodivine_algo_smt_inference::smt_solver::utils::{TypedAst, model_eval_bool};
use biodivine_algo_smt_inference::smt_solver::{SoftConstraintStrategy, Solver, SolverExtension};
use z3::Model;
use z3::ast::Bool;

/// Backends covering the plain `z3::Solver` (`HARD`) and `z3::Optimize` (`ENFORCED`). The
/// remaining strategies also use `z3::Solver`; assumptions only depend on the backend here.
const BACKENDS: [SoftConstraintStrategy; 2] = [
    SoftConstraintStrategy::HARD,
    SoftConstraintStrategy::ENFORCED,
];

/// An extension that adds one eager lemma in `pre_check` and one lazy lemma in `post_check`
/// whenever the current model violates it.
struct LemmaExtension {
    eager: Bool,
    eager_added: bool,
    lazy: Bool,
    lazy_added: bool,
}

impl SolverExtension for LemmaExtension {
    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        if self.eager_added {
            return Ok(Vec::new());
        }
        self.eager_added = true;
        Ok(vec![self.eager.clone()])
    }

    fn post_check(&mut self, model: &Model) -> anyhow::Result<Vec<Bool>> {
        if !self.lazy_added && !model_eval_bool(&self.lazy, model) {
            self.lazy_added = true;
            return Ok(vec![self.lazy.clone()]);
        }
        Ok(Vec::new())
    }
}

#[test]
fn extension_lemmas_remain_permanent_under_assumptions() -> anyhow::Result<()> {
    for strategy in BACKENDS {
        let eager = Bool::new_const("eager");
        let lazy = Bool::new_const("lazy");
        let extension = LemmaExtension {
            eager: eager.clone(),
            eager_added: false,
            lazy: lazy.clone(),
            lazy_added: false,
        };
        let mut solver = Solver::new(strategy, vec![Box::new(extension)])?;
        assert_eq!(solver.hard_constraints().count(), 0);

        // Under `!lazy`: pre-check adds `eager` (permanent), the candidate has `lazy = false`,
        // so post-check adds `lazy` (permanent), and the retry under `!lazy` is UNSAT.
        assert!(solver.check_with_assumptions(&[lazy.not()])?.is_none());
        assert_eq!(solver.hard_constraints().count(), 2);

        // Without assumptions the solver is SAT and both permanent lemmas hold.
        let model = solver
            .check()?
            .expect("the permanent lemmas are satisfiable");
        assert!(model_eval_bool(&eager, &model));
        assert!(model_eval_bool(&lazy, &model));

        // Both lemmas stay enforced for later checks under any assumptions.
        assert!(solver.check_with_assumptions(&[eager.not()])?.is_none());
        assert!(solver.check_with_assumptions(&[lazy.not()])?.is_none());
        assert_eq!(solver.hard_constraints().count(), 2);
        assert_eq!(solver.soft_constraints().count(), 0);
    }
    Ok(())
}

/// A solver enumerating the Boolean constant `a` with the given limit.
fn enumeration_solver(
    strategy: SoftConstraintStrategy,
    max_solutions: Option<usize>,
) -> anyhow::Result<(Solver, Bool)> {
    let a = Bool::new_const("a");
    let mut solver = Solver::new(strategy, vec![])?;
    let terms = vec![ProjectionTerm::Value(TypedAst::from(a.clone()))];
    solver.attach_enumeration(Box::new(ProjectionEnumeration::new(terms, max_solutions)))?;
    Ok((solver, a))
}

#[test]
fn enumeration_blocking_is_permanent_across_assumptions() -> anyhow::Result<()> {
    for strategy in BACKENDS {
        let (mut solver, a) = enumeration_solver(strategy, None)?;

        // UNSAT under contradictory assumptions does not count as a solution or add a block.
        assert!(
            solver
                .check_with_assumptions(&[a.clone(), a.not()])?
                .is_none()
        );
        let enumeration = solver.enumeration_extension().unwrap();
        assert_eq!(enumeration.solutions_found(), 0);
        assert_eq!(solver.hard_constraints().count(), 0);

        // First solution under `a`: returns `a = true` and permanently blocks `a = true`.
        let model = solver
            .check_with_assumptions(std::slice::from_ref(&a))?
            .expect("`a` is satisfiable");
        assert!(model_eval_bool(&a, &model));
        assert_eq!(solver.enumeration_extension().unwrap().solutions_found(), 1);
        assert_eq!(solver.hard_constraints().count(), 1);

        // A later check without assumptions finds the remaining solution (`a = false`), which
        // is blocked permanently as well.
        let model = solver.check()?.expect("`a = false` is still available");
        assert!(!model_eval_bool(&a, &model));
        assert_eq!(solver.enumeration_extension().unwrap().solutions_found(), 2);
        assert_eq!(solver.hard_constraints().count(), 2);

        // Enumeration is exhausted: assumptions cannot bypass the permanent blocks.
        assert!(solver.check()?.is_none());
        assert!(
            solver
                .check_with_assumptions(std::slice::from_ref(&a))?
                .is_none()
        );
        assert!(solver.check_with_assumptions(&[a.not()])?.is_none());
        assert_eq!(solver.hard_constraints().count(), 2);
    }
    Ok(())
}

#[test]
fn enumeration_limit_is_respected_with_assumptions() -> anyhow::Result<()> {
    for strategy in BACKENDS {
        let (mut solver, a) = enumeration_solver(strategy, Some(1))?;

        // The first solution is found under `a`; reaching the limit needs no blocking clause.
        let model = solver
            .check_with_assumptions(std::slice::from_ref(&a))?
            .expect("`a` is satisfiable");
        assert!(model_eval_bool(&a, &model));
        let enumeration = solver.enumeration_extension().unwrap();
        assert!(enumeration.limit_reached());
        assert_eq!(enumeration.solutions_found(), 1);
        assert_eq!(solver.hard_constraints().count(), 0);

        // Even under the opposite assumption, the reached limit stops the check before Z3.
        assert!(solver.check_with_assumptions(&[a.not()])?.is_none());
        assert!(solver.check()?.is_none());
        assert_eq!(solver.enumeration_extension().unwrap().solutions_found(), 1);
        assert_eq!(solver.hard_constraints().count(), 0);
    }
    Ok(())
}
