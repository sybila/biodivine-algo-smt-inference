use crate::smt_solver::typed_ast::TypedAst;
use crate::smt_solver::{AbstractSolver, IntFunction};
use auto_impl::auto_impl;
use z3::{FuncDecl, Model};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Monotonicity {
    Positive,
    Negative,
}

/// Trait implemented by solvers that can explicitly reason about functions with monotone inputs.
///
/// **All monotonicity properties of a function must be declared before the function is first
/// used in an assert.**
#[auto_impl(Box)]
pub trait AbstractMonotoneSolver: AbstractSolver {
    /// Declare the i-th argument of a function as *positively monotone*.
    ///
    /// What type of function can be declared as monotone is solver-dependent, but typically,
    /// the solver should support functions with domain/range using `Int` and `Bool` values.
    /// Returns an error result if the function-argument combination is not supported.
    fn set_monotone(&mut self, f: &FuncDecl, i: usize) -> Result<(), anyhow::Error>;

    /// Declare the i-th argument of a function as *negatively monotone*.
    ///
    /// What type of function can be declared as monotone is solver-dependent, but typically,
    /// the solver should support functions with domain/range using `Int` and `Bool` values.
    ///
    /// Returns an error result if the function-argument combination is not supported.
    fn set_antimonotone(&mut self, f: &FuncDecl, i: usize) -> Result<(), anyhow::Error>;

    /// Specify that an update function must map all input vectors within a given input space (given as
    /// two vectors of `args_low` and `args_high` bounds) to an output within given output bounds
    /// (`out_low` and `out_high`).
    ///
    /// This is currently used when encoding trap spaces, but the same registration may be reused
    /// for other high-level constraints in the future.
    ///
    /// Like monotonicity, this must be declared before the function is first used in an assert.
    /// The order of declaration is monotone first, then function space specification, then the rest.
    fn set_fn_space_specification(
        &mut self,
        f: &FuncDecl,
        args_low: &[TypedAst],
        args_high: &[TypedAst],
        out_low: &TypedAst,
        out_high: &TypedAst,
    ) -> Result<(), anyhow::Error>;

    /// Return `Some(true)` or `Some(false)` if the given function is declared as positively
    /// or negatively monotone, `None` otherwise.
    fn is_monotone(&self, f: &FuncDecl, i: usize) -> Option<Monotonicity>;

    /// Extract an [`IntFunction`] which describes all input points that are uniquely determined
    /// by the current Z3 model and query and all points that are transitively enforced by current
    /// monotonicity constraints.
    fn extract_monotone_function_points(
        &self,
        f: &FuncDecl,
        model: &Model,
    ) -> Result<IntFunction, anyhow::Error> {
        // TODO: Integrate function specifications into the resulting function.
        //       This can be done similar to `extract_function_points` but not evaluating the terms
        //       in assertions but rather evaluating low and high states of the specifications.

        let mut point_function = self.extract_function_points(f, model)?;
        for arg_index in 0..f.arity() {
            if let Some(monotone) = self.is_monotone(f, arg_index) {
                point_function.relax_monotone_argument(arg_index, monotone);
            }
        }
        Ok(point_function)
    }
}
