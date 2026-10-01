use std::fmt::Debug;
use downcast_rs::{impl_downcast, Downcast};
use either::Either;
use num_rational::BigRational;
use z3::ast::Bool;
use z3::{Model, Optimize};

/// Different ways the solver can react when encountering a soft constraint. The `FORBIDDEN`,
/// `IGNORED`, and `HARD` strategies can be implemented using [`z3::Solver`], while only the
/// `ENFORCED` strategy requires [`z3::Optimize`].
pub enum SoftConstraintStrategy {
    /// The solver should throw a runtime error when encountering a soft constraint.
    FORBIDDEN,
    /// The solver should silently ignore all soft constraints, only enforcing hard constraints.
    IGNORED,
    /// The solver should assert all soft constraints as hard constraints.
    HARD,
    /// The solver must actually optimize all encountered soft constraints.
    ENFORCED,
}

struct Solver {
    /// The internal solver implementation is chosen based on the `soft_constraint_strategy`.
    inner: Either<z3::Solver, z3::Optimize>,
    /// Indicate what should happen when the solver encounters a soft constraint.
    soft_constraint_strategy: SoftConstraintStrategy,
    /// Internal storage for remembering soft constraints.
    soft_constraints: Vec<(Bool, u32, BigRational)>,
    /// Internal storage for remembering hard constraints. TODO: We may not need this.
    hard_constraints: Vec<Bool>,
    extensions: Vec<DynSolverExtension>,
}

impl Solver {

    // TODO:
    //  Eventually, I would turn this into a builder; We will probably be adding other
    //  options later, so it may not be feasible to keep it all as constructor parameters.
    //  One point that needs to be preserved is that once the solver is built, the list of
    //  extensions is immutable.
    pub fn new(
        soft_constraint_strategy: SoftConstraintStrategy,
        extensions: Vec<DynSolverExtension>,
    ) -> Self {
        let inner = match soft_constraint_strategy {
            SoftConstraintStrategy::FORBIDDEN | SoftConstraintStrategy::IGNORED | SoftConstraintStrategy::HARD => {
                Either::Left(z3::Solver::new())
            }
            SoftConstraintStrategy::ENFORCED => {
                Either::Right(z3::Optimize::new())
            }
        };
        Solver {
            inner,
            soft_constraint_strategy,
            soft_constraints: Vec::new(),
            hard_constraints: Vec::new(),
            extensions,
        }
    }

    pub fn uses_optimization(&self) -> bool {
        self.inner.is_right()
    }

    pub fn assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        
        for extension in self.extensions.iter_mut() {
            extension.on_assert(formula)?;
        }
        match self.inner.as_ref() {
            Either::Left(solver) => {
                solver.assert(formula)
            }
            Either::Right(solver) => {
                solver.assert(formula)
            }
        };

        Ok(())
    }


    pub fn assert_soft(
        &mut self,
        formula: &Bool,
        class: u32,
        weight: BigRational,
    ) -> anyhow::Result<()> {
        unimplemented!()
    }

    pub fn get_assertions(&self) -> &[Bool] {
        &self.hard_constraints
    }

    pub fn get_soft_assertions(&self) -> &[(Bool, u32, BigRational)] {
        &self.soft_constraints
    }

}

trait SolverExtension: Downcast + Debug {

    fn on_assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        Ok(())
    }

    fn on_soft_assert(&mut self, formula: &Bool, class: u32, weight: BigRational) -> anyhow::Result<()> {
        Ok(())
    }

    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        Ok(Vec::new())
    }

    fn pre_check_soft(&mut self) -> anyhow::Result<Vec<(Bool, u32, BigRational)>> {
        Ok(Vec::new())
    }

    fn post_check(&mut self, model: &Model) -> anyhow::Result<Vec<Bool>> {
        Ok(Vec::new())
    }

    fn post_check_soft(&mut self, model: &Model) -> anyhow::Result<Vec<(Bool, u32, BigRational)>> {
        Ok(Vec::new())
    }

}

impl_downcast!(SolverExtension);

pub type DynSolverExtension = Box<dyn SolverExtension>;