//! Enumeration of solutions that differ in a *projection*: a list of [`ProjectionTerm`]s.
//!
//! After every solution, [`ProjectionEnumeration`] asserts a *blocking clause* (*block* for
//! short): a disjunction, each disjunct saying that a later solution differs from this one in a
//! projected term (e.g., `x != 1`). So later solutions differ in at least one projected term. The
//! disjuncts are literals, except for `%soft`, whose disjuncts are the violated soft constraints
//! themselves (formulas).
//!
//! Constants are blocked by their values. Uninterpreted functions are blocked point-based:
//! `f(p) != v` for the points `p` of the collected applications of `f` (see
//! [`PointBlockingStrategy`]). This only depends on the values of `f`, so the same combination of
//! projected functions is never reported twice, but several combinations can be merged into one
//! reported solution. There are some alternatives to that (term-based blocking) that can be adapted
//! later.
//!
//! Soft constraints ([`ProjectionTerm::MaximalSoftConstraints`]) are blocked by the set of soft
//! constraints a solution violates: a later solution must satisfy one of them.
//!
//! Under `ENFORCED` soft constraint strategy, the enumeration can also be limited to optimal
//! solutions (see [`ProjectionEnumeration::with_optimal_only`]).

use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::utils::{
    MapDynAst, TypedAst, extract_function_applications, model_eval_bool,
};
use crate::smt_solver::{EnumerationExtension, SolverExtension};
use anyhow::{anyhow, bail};
use either::Either;
use linked_hash_set::LinkedHashSet;
use log::info;
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::{BTreeMap, HashSet};
use z3::ast::{Ast, Bool, Real};
use z3::{FuncDecl, Model};

/// Selects which applications of the projected functions are collected, i.e., which points of
/// these functions are blocked. Blocking more points reports more (finer) solutions (by breaking
/// the "solution classes" into smaller ones), but the blocks get larger.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PointBlockingStrategy {
    /// Collect every application in every assertion, during the whole enumeration, including
    /// the `f(const)` applications introduced by the blocks (and the bounds and lemmas derived from
    /// them). Finest solutions (close to individual networks); the blocks grow up to the whole
    /// domain of each function.
    #[default]
    All,
    /// Like [`PointBlockingStrategy::All`], but skip the `f(const)` applications introduced by the
    /// blocks (unless they were collected before). A genuine application added later that is the
    /// same term as a block application is skipped too. If no new applications appear after the
    /// first pre-check, this is equivalent to [`PointBlockingStrategy::FirstPreCheck`].
    ExcludeBlocks,
    /// Collect only the applications asserted until the first pre-check finishes (constraints and
    /// the first round of bounds and lemmas), like the original iterator. Coarsest solutions,
    /// blocks of constant size.
    FirstPreCheck,
}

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
    /// Solutions differ in the values of this uninterpreted function at the points of its
    /// collected applications (from hard and soft assertions, see [`PointBlockingStrategy`]).
    //
    // TODO: This is all based on syntactic occurrences, not points the current model depends on.
    //       Blocking them can enumerate completions that differ only at unused inputs: dead
    //       `ite` branches of candidate perturbations, otherwise unconstrained state or
    //       perturbation atoms, unsatisfied soft constraints, and applications that appear only
    //       in extension lemmas or bounds (e.g., essentiality witnesses). Substituting the
    //       candidate selectors and simplifying would drop some dead `ite` branches, but does
    //       not fix the general relevance problem. See also the note on
    //       `ProblemEncoder::state_atoms`.
    FunctionPoints(FuncDecl),
    /// Every later solution must satisfy some soft constraint that the solution violates (soft
    /// constraints are collected from all soft assertions). Requires optimization (`ENFORCED`,
    /// checked when the extension is loaded), where this enumerates the solutions with maximal
    /// sets of satisfied soft constraints, cheapest first.
    /// Not an equivalence class: combined with other terms, a later solution either differs in
    /// them, or satisfies one of the violated constraints.
    MaximalSoftConstraints,
}

/// An [`EnumerationExtension`] that enumerates solutions differing in the given [`ProjectionTerm`]s
/// (see the module documentation), optionally limited to `max_solutions`.
#[derive(Debug)]
pub struct ProjectionEnumeration {
    terms: Vec<ProjectionTerm>,
    max_solutions: Option<usize>,
    solutions_found: usize,
    /// Collected applications of the functions of all [`ProjectionTerm::FunctionPoints`] terms.
    applications: BTreeMap<FunctionName, LinkedHashSet<TypedAst>>,
    /// Which function applications are to be collected.
    point_blocking_strategy: PointBlockingStrategy,
    /// Cleared once the first pre-check finishes ([`PointBlockingStrategy::FirstPreCheck`]).
    first_pre_check_pending: bool,
    /// Applications introduced by our own blocks ([`PointBlockingStrategy::ExcludeBlocks`]).
    block_applications: HashSet<TypedAst>,
    /// Collected soft assertions (formula, priority class, weight), see
    /// [`Self::is_collecting_soft_constraints`].
    soft_constraints: Vec<(Bool, u32, BigRational)>,
    /// A helper flag whether there is a [`ProjectionTerm::MaximalSoftConstraints`] term. Just
    /// used for performance optimization.
    projects_soft_constraints: bool,
    /// Only enumerate solutions as good as the first one (see [`Self::with_optimal_only`]).
    optimal_only: bool,
    /// The cost of the first optimal solution per priority class ([`Self::with_optimal_only`]).
    optimal_cost: Option<BTreeMap<u32, BigRational>>,
    /// The cost bound of [`Self::with_optimal_only`], built with the first solution and asserted
    /// in the next pre-check.
    pending_optimal_bound: Option<Bool>,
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
        let projects_soft_constraints = terms
            .iter()
            .any(|term| matches!(term, ProjectionTerm::MaximalSoftConstraints));
        ProjectionEnumeration {
            terms,
            max_solutions,
            solutions_found: 0,
            applications,
            point_blocking_strategy: PointBlockingStrategy::default(),
            first_pre_check_pending: true,
            block_applications: HashSet::new(),
            soft_constraints: Vec::new(),
            projects_soft_constraints,
            optimal_only: false,
            optimal_cost: None,
            pending_optimal_bound: None,
        }
    }

    /// Use the given [`PointBlockingStrategy`] (the default is [`PointBlockingStrategy::All`]).
    pub fn with_fn_point_blocking_strategy(mut self, strategy: PointBlockingStrategy) -> Self {
        self.point_blocking_strategy = strategy;
        self
    }

    /// Only enumerate optimal solutions (default `false`). Requires optimization
    /// (`SoftConstraintStrategy::ENFORCED`, checked when the extension is loaded), where the
    /// first solution is optimal. Relies on Z3's default lexicographic priorities.
    ///
    /// After the first solution, every priority class is bounded by its cost in the first
    /// solution (the total weight of its violated soft constraints), so worse solutions become
    /// unsatisfiable. The bound only covers the soft constraints known at the first solution, so
    /// [`SolverExtension::post_check`] also stops the enumeration (by asserting `false`) at the
    /// first accepted model that is worse: accepted models come in non-decreasing
    /// (lexicographic) cost, so no optimal one remains. This covers soft assertions that other
    /// extensions add while solving.
    pub fn with_optimal_only(mut self, optimal_only: bool) -> Self {
        self.optimal_only = optimal_only;
        self
    }

    /// The terms that distinguish enumerated solutions.
    pub fn terms(&self) -> &[ProjectionTerm] {
        &self.terms
    }

    /// The maximum number of enumerated solutions (`None` means no limit).
    pub fn max_solutions(&self) -> Option<usize> {
        self.max_solutions
    }

    /// Collect the applications of projected functions in `formula` (see [`Self::should_collect`]).
    fn collect_applications(&mut self, formula: &Bool) -> anyhow::Result<()> {
        if !self.is_collecting_applications() {
            return Ok(()); // Skip the (potentially expensive) extraction of applications.
        }

        for application in extract_function_applications(formula) {
            let name = application.decl().name();
            if !self.applications.contains_key(&name) {
                continue; // Not a projected function.
            }
            let application = TypedAst::try_from(application)?;
            if self.should_collect(&application) {
                self.applications
                    .get_mut(&name)
                    .expect("Correctness violation: Projected function must be tracked.")
                    .insert(application);
            }
        }
        Ok(())
    }

    /// Whether soft assertions are collected: they are needed by a
    /// [`ProjectionTerm::MaximalSoftConstraints`] term and by [`Self::with_optimal_only`].
    fn is_collecting_soft_constraints(&self) -> bool {
        self.projects_soft_constraints || self.optimal_only
    }

    /// Whether any new application can still be collected: there are some projected functions,
    /// and the first pre-check has not finished yet under [`PointBlockingStrategy::FirstPreCheck`].
    fn is_collecting_applications(&self) -> bool {
        !self.applications.is_empty()
            && (self.point_blocking_strategy != PointBlockingStrategy::FirstPreCheck
                || self.first_pre_check_pending)
    }

    /// Whether a new application is collected under the [`PointBlockingStrategy`]. Already
    /// collected applications stay collected.
    fn should_collect(&self, application: &TypedAst) -> bool {
        match self.point_blocking_strategy {
            PointBlockingStrategy::All => true,
            PointBlockingStrategy::ExcludeBlocks => !self.block_applications.contains(application),
            PointBlockingStrategy::FirstPreCheck => self.first_pre_check_pending,
        }
    }

    /// Build the blocking clause of `model`, together with the function applications it
    /// introduces. Each disjunct says that a later solution differs from `model` in one item.
    fn mk_blocking_clause(&self, model: &Model) -> anyhow::Result<(Bool, Vec<TypedAst>)> {
        // Some terms can repeat (e.g., overlapping projections), so keep each disjunct once.
        let mut disjuncts = LinkedHashSet::new();
        let mut block_applications = Vec::new();
        for term in &self.terms {
            match term {
                ProjectionTerm::Value(term) => {
                    disjuncts.insert(mk_value_eq(term, model)?.not());
                }
                ProjectionTerm::Guarded { selector, value } => {
                    if !model_eval_bool(selector, model) {
                        disjuncts.insert(selector.clone());
                        continue;
                    }
                    disjuncts.insert(selector.not());
                    if let Some(value) = value {
                        disjuncts.insert(mk_value_eq(value, model)?.not());
                    }
                }
                ProjectionTerm::MaximalSoftConstraints => {
                    // Satisfy some soft constraint that `model` violates.
                    for (constraint, _, _) in &self.soft_constraints {
                        if !model_eval_bool(constraint, model) {
                            disjuncts.insert(constraint.clone());
                        }
                    }
                }
                ProjectionTerm::FunctionPoints(declaration) => {
                    for (application, output) in self.mk_function_points(declaration, model)? {
                        disjuncts.insert(application.eq(&output)?.not());
                        block_applications.push(application);
                    }
                }
            }
        }
        info!(
            "Enumeration: created a blocking clause with {} disjunct(s).",
            disjuncts.len()
        );
        Ok((Bool::or(&Vec::from_iter(disjuncts)), block_applications))
    }

    /// The cost of `model` per priority class: the total weight of the violated soft
    /// constraints known so far (every class with a known soft constraint has an entry).
    fn compute_cost(&self, model: &Model) -> BTreeMap<u32, BigRational> {
        let mut costs = BTreeMap::new();
        for (constraint, class, weight) in &self.soft_constraints {
            let cost = costs.entry(*class).or_insert_with(BigRational::zero);
            if !model_eval_bool(constraint, model) {
                *cost += weight;
            }
        }
        costs
    }

    /// Create a formula that enforces that for every priority class, the total weight of the
    /// violated soft constraints known so far is at most its value in `costs` (see
    /// [`Self::with_optimal_only`]).
    fn mk_optimal_bound(&self, costs: &BTreeMap<u32, BigRational>) -> Bool {
        // Per class: the penalty terms `ite(c, 0, w)`.
        let mut penalties: BTreeMap<u32, Vec<Real>> = BTreeMap::new();
        let zero = Real::from_big_rational(&BigRational::zero());
        for (constraint, class, weight) in &self.soft_constraints {
            penalties
                .entry(*class)
                .or_default()
                .push(constraint.ite(&zero, &Real::from_big_rational(weight)));
        }
        let bounds = penalties
            .into_iter()
            .map(|(class, penalties)| {
                let cost = costs.get(&class).cloned().unwrap_or_else(BigRational::zero);
                Real::add(&penalties).le(Real::from_big_rational(&cost))
            })
            .collect::<Vec<_>>();
        Bool::and(&bounds)
    }

    /// Whether `model` (accepted by every other extension) costs more than the first solution
    /// in some priority class (see [`Self::with_optimal_only`]). A class without a known soft
    /// constraint at the first solution had cost `0` there.
    fn is_worse_than_optimal(&self, model: &Model) -> bool {
        let Some(optimal) = &self.optimal_cost else {
            return false;
        };
        let zero = BigRational::zero();
        self.compute_cost(model)
            .iter()
            .any(|(class, cost)| cost != optimal.get(class).unwrap_or(&zero))
    }
}

impl ProjectionEnumeration {
    /// The unique points of the collected applications of `declaration` in `model`, each as an
    /// application `f(p)` with constant arguments, together with its constant value.
    fn mk_function_points(
        &self,
        declaration: &FuncDecl,
        model: &Model,
    ) -> anyhow::Result<Vec<(TypedAst, TypedAst)>> {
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
        let points = points
            .into_iter()
            .map(|(arguments, output)| {
                let point = declaration.apply(&arguments.iter().dyn_vec());
                (TypedAst::cast_dynamic(output.ast_type(), point), output)
            })
            .collect();
        Ok(points)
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
    /// Soft constraint projection and [`Self::with_optimal_only`] need an optimizing solver
    /// (`SoftConstraintStrategy::ENFORCED`); other strategies have no cheapest-first order.
    fn on_load(&mut self, solver: &Either<z3::Solver, z3::Optimize>) -> anyhow::Result<()> {
        if solver.is_left() {
            if self.projects_soft_constraints {
                bail!(
                    "Projecting onto soft constraints (`%soft`) requires the `enforced` soft constraint strategy"
                );
            }
            if self.optimal_only {
                bail!(
                    "Enumerating only optimal solutions requires the `enforced` soft constraint strategy"
                );
            }
        }
        Ok(())
    }

    fn on_assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        self.collect_applications(formula)
    }

    fn on_soft_assert(
        &mut self,
        formula: &Bool,
        class: u32,
        weight: &BigRational,
    ) -> anyhow::Result<()> {
        if self.is_collecting_soft_constraints() {
            self.soft_constraints
                .push((formula.clone(), class, weight.clone()));
        }
        self.collect_applications(formula)
    }

    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        // This extension runs last and pre-check stops at the first extension that adds
        // assertions, so the first call means the first pre-check has finished.
        self.first_pre_check_pending = false;
        Ok(Vec::from_iter(self.pending_optimal_bound.take()))
    }

    /// With [`Self::with_optimal_only`], stop at the first accepted model that is worse than the
    /// first solution. This extension runs last, so every other extension accepted `model`.
    ///
    /// Relies on the fact that solutions are enumerated in non-decreasing lexicographic order of
    /// costs.
    fn post_check(&mut self, model: &Model) -> anyhow::Result<Vec<Bool>> {
        if self.optimal_only && self.is_worse_than_optimal(model) {
            info!("Enumeration: the next solution is not optimal; no optimal solution remains.");
            return Ok(vec![Bool::from_bool(false)]);
        }
        Ok(Vec::new())
    }
}

impl EnumerationExtension for ProjectionEnumeration {
    fn on_solution(&mut self, model: &Model) -> anyhow::Result<Option<Bool>> {
        self.solutions_found += 1;
        if self.limit_reached() {
            // No further solution will be requested, so blocking would only add overhead.
            return Ok(None);
        }
        if self.optimal_only && self.solutions_found == 1 {
            let costs = self.compute_cost(model);
            self.pending_optimal_bound = Some(self.mk_optimal_bound(&costs));
            self.optimal_cost = Some(costs);
        }
        let (blocking_clause, block_applications) = self.mk_blocking_clause(model)?;
        if self.point_blocking_strategy == PointBlockingStrategy::ExcludeBlocks {
            // Remember the applications introduced by this block, so that they are not collected.
            self.block_applications.extend(block_applications);
        }
        Ok(Some(blocking_clause))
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
    use super::{PointBlockingStrategy, ProjectionEnumeration, ProjectionTerm};
    use crate::smt_solver::utils::{TypedAst, model_eval_bool};
    use crate::smt_solver::{SoftConstraintStrategy, Solver, SolverExtension};
    use num_rational::BigRational;
    use num_traits::One;
    use std::collections::{BTreeSet, HashSet};
    use z3::ast::{Bool, Int};
    use z3::{FuncDecl, Model, Sort};

    const STRATEGIES: [PointBlockingStrategy; 3] = [
        PointBlockingStrategy::All,
        PointBlockingStrategy::ExcludeBlocks,
        PointBlockingStrategy::FirstPreCheck,
    ];

    /// `f(argument)` for a Boolean function `f`.
    fn apply(f: &FuncDecl, argument: &Bool) -> Bool {
        f.apply(&[argument]).as_bool().unwrap()
    }

    /// A solver enumerating the Boolean function `f: Bool -> Bool` (and nothing else) with the
    /// given strategy. Returns the solver and `f`.
    fn function_solver(strategy: PointBlockingStrategy) -> anyhow::Result<(Solver, FuncDecl)> {
        let mk_f = || FuncDecl::new("f", &[&Sort::bool()], &Sort::bool());
        let mut solver = Solver::new(SoftConstraintStrategy::HARD, vec![])?;
        let enumeration =
            ProjectionEnumeration::new(vec![ProjectionTerm::FunctionPoints(mk_f())], None)
                .with_fn_point_blocking_strategy(strategy);
        solver.attach_enumeration(Box::new(enumeration))?;
        Ok((solver, mk_f()))
    }

    /// Assert a tautology that mentions `application`, so that it is collected.
    fn mention(solver: &mut Solver, application: &Bool) -> anyhow::Result<()> {
        solver.assert(&Bool::or(&[application.clone(), application.not()]))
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
            seen.insert((model_eval_bool(&a, model), model_eval_bool(&b, model)));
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
            let selected = model_eval_bool(&s, model);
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
            let value = model_eval_bool(&self.a, model);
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
            values.push(model_eval_bool(&a, model));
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

    #[test]
    fn point_blocking_strategies_collect_different_applications() -> anyhow::Result<()> {
        // `f(true)` and `f(x)` are asserted before the first check, `f(z)` between two checks.
        // With `x = false`, the first block introduces `f(false)` (a new block term) and
        // `f(true)` (already collected before, so it stays collected).
        for strategy in STRATEGIES {
            let (mut solver, f) = function_solver(strategy)?;
            let (x, z) = (Bool::new_const("x"), Bool::new_const("z"));
            let (f_true, f_false) = (
                apply(&f, &Bool::from_bool(true)),
                apply(&f, &Bool::from_bool(false)),
            );
            let (f_x, f_z) = (apply(&f, &x), apply(&f, &z));
            solver.assert(&x.not())?;
            mention(&mut solver, &f_true)?;
            mention(&mut solver, &f_x)?;
            assert!(solver.check()?.is_some());
            mention(&mut solver, &f_z)?;
            assert!(solver.check()?.is_some());

            let enumeration = solver
                .enumeration_extension()
                .and_then(|it| it.downcast_ref::<ProjectionEnumeration>())
                .unwrap();
            let collected = enumeration.applications["f"]
                .iter()
                .map(|it| it.to_string())
                .collect::<BTreeSet<_>>();
            let names = |terms: &[&Bool]| {
                terms
                    .iter()
                    .map(|it| it.to_string())
                    .collect::<BTreeSet<_>>()
            };
            let expected = match strategy {
                // Every block point is collected, so `f(false)` as well.
                PointBlockingStrategy::All => names(&[&f_true, &f_false, &f_x, &f_z]),
                PointBlockingStrategy::ExcludeBlocks => names(&[&f_true, &f_x, &f_z]),
                PointBlockingStrategy::FirstPreCheck => names(&[&f_true, &f_x]),
            };
            assert_eq!(collected, expected, "{strategy:?}");
        }
        Ok(())
    }

    #[test]
    fn point_blocking_reports_each_function_at_most_once() -> anyhow::Result<()> {
        // `f: Bool -> Bool` has 4 total functions. Whatever is blocked, two reported solutions
        // must never have the same `f`.
        for strategy in STRATEGIES {
            let (mut solver, f) = function_solver(strategy)?;
            let x = Bool::new_const("x");
            mention(&mut solver, &apply(&f, &x))?;

            let mut functions = HashSet::new();
            solver.check_enumerate(|_, model, _| {
                let table = [false, true]
                    .map(|input| model_eval_bool(&apply(&f, &Bool::from_bool(input)), model));
                assert!(
                    functions.insert(table),
                    "{strategy:?} reported {table:?} twice"
                );
                Ok(())
            })?;
            assert!(functions.len() <= 4);
        }
        Ok(())
    }

    #[test]
    fn maximal_soft_constraints_reports_maximal_satisfied_sets() -> anyhow::Result<()> {
        // Soft `a`, `b` (weight 1) and hard `!(a & b)`: the optimum violates exactly one of them.
        // After violating `{a}`, `a` must hold; after `{b}`, also `b`, which is UNSAT. Violating
        // `{a, b}` is dominated by both, so it is never reported.
        let (a, b) = (Bool::new_const("a"), Bool::new_const("b"));
        let mut solver = Solver::new(SoftConstraintStrategy::ENFORCED, vec![])?;
        let terms = vec![ProjectionTerm::MaximalSoftConstraints];
        solver.attach_enumeration(Box::new(ProjectionEnumeration::new(terms, None)))?;
        solver.assert(&Bool::and(&[a.clone(), b.clone()]).not())?;
        solver.assert_soft(&a, 0, &BigRational::one())?;
        solver.assert_soft(&b, 0, &BigRational::one())?;

        let mut violated = BTreeSet::new();
        let found = solver.check_enumerate(|_, model, _| {
            violated.insert((!model_eval_bool(&a, model), !model_eval_bool(&b, model)));
            Ok(())
        })?;
        assert_eq!(found, 2);
        assert_eq!(violated, BTreeSet::from([(true, false), (false, true)]));
        Ok(())
    }

    #[test]
    fn optimal_only_stops_after_optimal_solutions() -> anyhow::Result<()> {
        // Soft `a`, `b` (weight 1) and hard `!(a & b)`: three solutions, two of them optimal
        // (penalty 1). The third one (penalty 2) is only reported without `optimal_only`.
        let (a, b) = (Bool::new_const("a"), Bool::new_const("b"));
        for (optimal_only, expected) in [(false, 3), (true, 2)] {
            let mut solver = Solver::new(SoftConstraintStrategy::ENFORCED, vec![])?;
            let terms = vec![
                ProjectionTerm::Value(TypedAst::from(a.clone())),
                ProjectionTerm::Value(TypedAst::from(b.clone())),
            ];
            let enumeration =
                ProjectionEnumeration::new(terms, None).with_optimal_only(optimal_only);
            solver.attach_enumeration(Box::new(enumeration))?;
            solver.assert(&Bool::and(&[a.clone(), b.clone()]).not())?;
            solver.assert_soft(&a, 0, &BigRational::one())?;
            solver.assert_soft(&b, 0, &BigRational::one())?;
            assert_eq!(solver.check_enumerate(|_, _, _| Ok(()))?, expected);
        }
        Ok(())
    }
}
