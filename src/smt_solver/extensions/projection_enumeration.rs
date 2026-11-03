use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::utils::{MapDynAst, TypedAst, extract_function_applications};
use crate::smt_solver::{EnumerationExtension, SolverExtension};
use anyhow::anyhow;
use linked_hash_set::LinkedHashSet;
use num_rational::BigRational;
use std::collections::BTreeMap;
use z3::ast::{Ast, Bool};
use z3::{FuncDecl, Model};

/// A single projected element whose value distinguishes solutions enumerated by
/// [`ProjectionEnumeration`].
#[derive(Debug)]
pub enum ProjectionTerm {
    /// Solutions differ in the value of this term.
    Value(TypedAst),
    /// Solutions differ in the value of the `selector`, and if the `selector` is true, also in
    /// the value of the `value` term (if given). This could be for example a candidate perturbation
    /// parameter that may or may not be applied.
    Guarded {
        selector: Bool,
        value: Option<TypedAst>,
    },
    /// Solutions differ in the evaluated points (argument values and output value) of the
    /// applications of this uninterpreted function. The applications are collected from all
    /// (hard and soft) assertions during the whole enumeration. Soft assertions count even if
    /// the solver does not enforce them, the same way as for any other extension.
    ///
    /// TODO: This is the point-based blocking of the original `InferenceProblemIterator`. It is
    ///   to be replaced by term-based blocking, which fixes the application terms together with
    ///   their argument terms instead of introducing new `f(const)` terms.
    ///
    /// TODO: Collecting applications from all assertions also collects the `f(const)`
    ///   applications introduced by our own blocking formulas (and the bounds and lemmas that
    ///   other extensions derive from them). These points are only constrained by the blocks,
    ///   so later blocks also distinguish solutions that differ only there. As a result, one
    ///   class of solutions (w.r.t. the projection) can be reported more than once, by
    ///   different representatives. Term-based blocking introduces no new applications,
    ///   which resolves this.
    //
    // TODO: These is all based on syntactic occurrences, not points the current model depends on.
    //       Blocking them can enumerate completions that differ only at unused inputs: dead
    //       `ite` branches of candidate perturbations, unused state/perturbation atoms,
    //       unsatisfied soft constraints, and applications that appear only in extension
    //       lemmas or bounds. Substituting the candidate selectors and simplifying would drop
    //       some dead `ite` branches, but does not fix the general relevance problem. See also
    //       the TODO on `ProblemEncoder::state_atoms`.
    FunctionPoints(FuncDecl),
}

/// An [`EnumerationExtension`] implementation that enumerates solutions that differ in the values
/// of the given [`ProjectionTerm`] list. Solutions that only differ in other symbols are considered
/// the same, and only one of them is reported.
///
/// Optionally, the number of enumerated solutions can be limited by `max_solutions`.
#[derive(Debug)]
pub struct ProjectionEnumeration {
    terms: Vec<ProjectionTerm>,
    max_solutions: Option<usize>,
    solutions_found: usize,
    /// Applications of the functions of all [`ProjectionTerm::FunctionPoints`] terms.
    /// These are gradually collected from all assertions.
    applications: BTreeMap<FunctionName, LinkedHashSet<TypedAst>>,
}

impl ProjectionEnumeration {
    /// Create a new [`ProjectionEnumeration`] over the given `terms`, with an optional limit
    /// on the number of solutions (`None` means no limit).
    ///
    /// Note that an empty list of terms means all solutions are considered the same,
    /// i.e., at most one solution is enumerated.
    pub fn new(terms: Vec<ProjectionTerm>, max_solutions: Option<usize>) -> Self {
        // Initialize the application collections (empty for now) for all functions.
        let applications = terms
            .iter()
            .filter_map(|term| match term {
                ProjectionTerm::FunctionPoints(declaration) => {
                    Some((declaration.name(), LinkedHashSet::new()))
                }
                _ => None,
            })
            .collect();
        ProjectionEnumeration {
            terms,
            max_solutions,
            solutions_found: 0,
            applications,
        }
    }

    /// The terms that distinguish enumerated solutions.
    pub fn terms(&self) -> &[ProjectionTerm] {
        &self.terms
    }

    /// The maximum number of enumerated solutions (`None` means no limit).
    pub fn max_solutions(&self) -> Option<usize> {
        self.max_solutions
    }

    /// Remember the applications of all projected functions that appear in `formula`
    /// (see the TODO on [`ProjectionTerm::FunctionPoints`]).
    fn collect_applications(&mut self, formula: &Bool) -> anyhow::Result<()> {
        for application in extract_function_applications(formula) {
            if let Some(known) = self.applications.get_mut(&application.decl().name()) {
                known.insert(TypedAst::try_from(application)?);
            }
        }
        Ok(())
    }

    /// Build a formula that is true in every model that shares the values of all projected
    /// terms with the given `model`.
    fn mk_block(&self, model: &Model) -> anyhow::Result<Bool> {
        // Some terms can repeat (e.g., overlapping projections), so keep each clause once.
        let mut clauses = LinkedHashSet::new();
        for term in &self.terms {
            match term {
                ProjectionTerm::Value(term) => {
                    clauses.insert(mk_value_eq(term, model)?);
                }
                ProjectionTerm::Guarded { selector, value } => {
                    let is_selected = model
                        .eval(selector, true)
                        .and_then(|it| it.as_bool())
                        .ok_or_else(|| anyhow!("Selector `{selector}` cannot be evaluated."))?;
                    if !is_selected {
                        clauses.insert(selector.not());
                        continue;
                    }
                    clauses.insert(selector.clone());
                    if let Some(value) = value {
                        clauses.insert(mk_value_eq(value, model)?);
                    }
                }
                ProjectionTerm::FunctionPoints(declaration) => {
                    for point in self.mk_function_points(declaration, model)? {
                        clauses.insert(point);
                    }
                }
            }
        }
        Ok(Bool::and(&Vec::from_iter(clauses)))
    }
}

impl ProjectionEnumeration {
    /// Build a formula `f(args) == output` for every unique point (argument values and output
    /// value) of the collected applications of `declaration`, evaluated in `model`.
    fn mk_function_points(
        &self,
        declaration: &FuncDecl,
        model: &Model,
    ) -> anyhow::Result<Vec<Bool>> {
        // Helper function to evaluate a term in the given model.
        let eval = |term: &TypedAst| {
            term.eval_in(model)
                .ok_or_else(|| anyhow!("Term `{term}` cannot be evaluated."))
        };

        let mut points = LinkedHashSet::new();
        for application in &self.applications[&declaration.name()] {
            let arguments = application
                .typed_children()
                .ok_or_else(|| anyhow!("Application `{application}` has invalid arguments."))?
                .iter()
                .map(eval)
                .collect::<anyhow::Result<Vec<_>>>()?;
            points.insert((arguments, eval(application)?));
        }
        points
            .into_iter()
            .map(|(arguments, output)| {
                let point = declaration.apply(&arguments.iter().dyn_vec());
                TypedAst::cast_dynamic(output.ast_type(), point).eq(&output)
            })
            .collect()
    }
}

/// Build a formula `term == value`, where `value` is the constant `term` evaluates to in `model`.
fn mk_value_eq(term: &TypedAst, model: &Model) -> anyhow::Result<Bool> {
    let value = term
        .eval_as_constant(model)
        .ok_or_else(|| anyhow!("Term `{term}` does not evaluate to a constant."))?;
    term.eq(&term.ast_type().new_value(value))
}

impl SolverExtension for ProjectionEnumeration {
    fn on_assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        self.collect_applications(formula)
    }

    fn on_soft_assert(
        &mut self,
        formula: &Bool,
        _class: u32,
        _weight: &BigRational,
    ) -> anyhow::Result<()> {
        self.collect_applications(formula)
    }
}

impl EnumerationExtension for ProjectionEnumeration {
    fn on_solution(&mut self, model: &Model) -> anyhow::Result<Option<Bool>> {
        self.solutions_found += 1;
        if self.limit_reached() {
            // No further solution will be requested, so blocking would only add overhead.
            return Ok(None);
        }
        Ok(Some(self.mk_block(model)?.not()))
    }

    fn solutions_found(&self) -> usize {
        self.solutions_found
    }

    fn limit_reached(&self) -> bool {
        self.max_solutions
            .is_some_and(|max| self.solutions_found >= max)
    }
}

#[cfg(test)]
mod tests {
    use super::{ProjectionEnumeration, ProjectionTerm};
    use crate::smt_solver::utils::TypedAst;
    use crate::smt_solver::{SoftConstraintStrategy, Solver, SolverExtension};
    use std::collections::BTreeSet;
    use z3::Model;
    use z3::ast::{Bool, Int};

    fn eval_bool(formula: &Bool, model: &Model) -> bool {
        model
            .eval(formula, true)
            .and_then(|it| it.as_bool())
            .unwrap()
    }

    /// Two unconstrained Boolean constants and an enumeration projected onto both.
    fn two_bools_solver(max_solutions: Option<usize>) -> anyhow::Result<(Solver, Bool, Bool)> {
        let a = Bool::new_const("a");
        let b = Bool::new_const("b");
        let mut solver = Solver::new(SoftConstraintStrategy::HARD, vec![])?;
        let terms = vec![
            ProjectionTerm::Value(TypedAst::from(a.clone())),
            ProjectionTerm::Value(TypedAst::from(b.clone())),
        ];
        solver.attach_enumeration(Box::new(ProjectionEnumeration::new(terms, max_solutions)))?;
        Ok((solver, a, b))
    }

    #[test]
    fn check_enumerate_passes_every_solution_to_handler() -> anyhow::Result<()> {
        let (mut solver, a, b) = two_bools_solver(None)?;
        let mut seen = BTreeSet::new();
        let mut indices = Vec::new();
        let found = solver.check_enumerate(|_, model, index| {
            seen.insert((eval_bool(&a, model), eval_bool(&b, model)));
            indices.push(index);
            Ok(())
        })?;
        assert_eq!(found, 4);
        assert_eq!(seen.len(), 4);
        assert_eq!(indices, vec![1, 2, 3, 4]);
        Ok(())
    }

    #[test]
    fn limit_stops_enumeration_without_blocking_last_solution() -> anyhow::Result<()> {
        let (mut solver, _, _) = two_bools_solver(Some(2))?;
        let found = solver.check_enumerate(|_, _, _| Ok(()))?;
        assert_eq!(found, 2);
        assert!(solver.enumeration_extension().unwrap().limit_reached());
        // Only the first solution is blocked; the one that reached the limit is not.
        assert_eq!(solver.hard_constraints().count(), 1);
        // Further checks (including manual ones) report no more solutions.
        assert!(solver.check()?.is_none());
        assert_eq!(solver.hard_constraints().count(), 1);
        Ok(())
    }

    #[test]
    fn guarded_value_only_counts_when_selected() -> anyhow::Result<()> {
        // `v` only matters when `s` is true: one unselected solution plus three selected ones.
        let s = Bool::new_const("s");
        let v = Int::new_const("v");
        let mut solver = Solver::new(SoftConstraintStrategy::HARD, vec![])?;
        let terms = vec![ProjectionTerm::Guarded {
            selector: s.clone(),
            value: Some(TypedAst::from(v.clone())),
        }];
        solver.attach_enumeration(Box::new(ProjectionEnumeration::new(terms, None)))?;
        solver.assert(&v.ge(Int::from_u64(0)))?;
        solver.assert(&v.le(Int::from_u64(2)))?;

        let mut seen = BTreeSet::new();
        solver.check_enumerate(|_, model, _| {
            let selected = eval_bool(&s, model);
            let value = selected.then(|| model.eval(&v, true).and_then(|it| it.as_u64()).unwrap());
            assert!(seen.insert(value));
            Ok(())
        })?;
        assert_eq!(seen, BTreeSet::from([None, Some(0), Some(1), Some(2)]));
        Ok(())
    }

    /// Regular extension that rejects the first candidate model by forbidding its value of `a`.
    #[derive(Debug)]
    struct RejectFirst {
        a: Bool,
        rejected: Option<bool>,
    }

    impl SolverExtension for RejectFirst {
        fn post_check(&mut self, model: &Model) -> anyhow::Result<Vec<Bool>> {
            if self.rejected.is_some() {
                return Ok(Vec::new());
            }
            let value = eval_bool(&self.a, model);
            self.rejected = Some(value);
            Ok(vec![self.a.iff(Bool::from_bool(!value))])
        }
    }

    #[test]
    fn rejected_candidates_never_reach_enumeration() -> anyhow::Result<()> {
        let a = Bool::new_const("a");
        let reject_first = RejectFirst {
            a: a.clone(),
            rejected: None,
        };
        let mut solver = Solver::new(SoftConstraintStrategy::HARD, vec![Box::new(reject_first)])?;
        let terms = vec![ProjectionTerm::Value(TypedAst::from(a.clone()))];
        solver.attach_enumeration(Box::new(ProjectionEnumeration::new(terms, None)))?;

        let mut values = Vec::new();
        let found = solver.check_enumerate(|_, model, _| {
            values.push(eval_bool(&a, model));
            Ok(())
        })?;

        // The rejected candidate value is never reported, only the other one.
        let rejected = solver
            .find_extension::<RejectFirst>()
            .and_then(|it| it.rejected)
            .expect("The first candidate must be rejected.");
        assert_eq!(found, 1);
        assert_eq!(values, vec![!rejected]);
        Ok(())
    }

    #[test]
    fn attach_enumeration_preconditions() -> anyhow::Result<()> {
        // At most one enumeration extension can be attached.
        let (mut solver, _, _) = two_bools_solver(None)?;
        let second = ProjectionEnumeration::new(Vec::new(), None);
        assert!(solver.attach_enumeration(Box::new(second)).is_err());

        // It must be attached before any assertion.
        let mut solver = Solver::new(SoftConstraintStrategy::HARD, vec![])?;
        solver.assert(&Bool::new_const("h"))?;
        let enumeration = ProjectionEnumeration::new(Vec::new(), None);
        assert!(solver.attach_enumeration(Box::new(enumeration)).is_err());
        assert!(solver.enumeration_extension().is_none());
        Ok(())
    }
}
