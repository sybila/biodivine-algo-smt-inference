use std::collections::BTreeMap;

use crate::smt_solver::typed_ast::{AstType, TypedAst};
use crate::smt_solver::{
    AbstractSolver, FnSpec, IntAtom, IntFunction, MonotoneFnSpec, extract_function_type_signature,
    model_eval_fn_spec_args, model_eval_fn_spec_output, signature_is_boolean,
};
use auto_impl::auto_impl;
use linked_hash_set::LinkedHashSet;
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

    /// Get the function space specifications for the given function enriched with monotonicity.
    /// Returns an empty vector if the function has no declared function space specifications.
    fn get_fn_specifications(&self, f: &FuncDecl) -> LinkedHashSet<MonotoneFnSpec>;

    /// Return `Some(true)` or `Some(false)` if the given function is declared as positively
    /// or negatively monotone, `None` otherwise.
    fn is_monotone(&self, f: &FuncDecl, i: usize) -> Option<Monotonicity>;

    /// Extract an [`IntFunction`] which describes all input points that are uniquely determined
    /// by the current Z3 model and function space specifications and all points that are transitively
    /// enforced by current monotonicity constraints.
    ///
    /// TODO: Currently, this only supports Boolean function specifications.
    fn extract_spec_monotone_fn_points(
        &self,
        f: &FuncDecl,
        model: &Model,
    ) -> Result<IntFunction, anyhow::Error> {
        let signature = extract_function_type_signature(f)?;
        assert!(signature_is_boolean(&signature));

        // Extract all function space specifications for the given function, both original and monotonized.
        let fn_specs: Vec<FnSpec> = self
            .get_fn_specifications(f)
            .iter()
            .flat_map(|spec| spec.all_specs().into_iter().cloned())
            .collect();

        // Evaluate the function space specifications for the given model and collect them.
        let mut terms: BTreeMap<u32, Vec<Vec<IntAtom>>> = BTreeMap::new();
        for fn_spec in fn_specs {
            assert!(fn_spec.is_boolean());

            let out_bounds = model_eval_fn_spec_output(&fn_spec, model);
            if out_bounds == (0, 1) && fn_spec.output_type() == AstType::Bool {
                continue; // Ignore the trivially satisfied Boolean specifications
            }

            let args = model_eval_fn_spec_args(&fn_spec, model);
            let args = args
                .into_iter()
                .enumerate()
                .map(|(i, (low, high))| {
                    if low == high {
                        IntAtom::eq(i, low)
                    } else {
                        assert!(low == 0 && high == 1);
                        IntAtom::ge(i, 0) // Trivially satisfied atom 
                    }
                })
                .collect::<Vec<_>>();

            assert_eq!(out_bounds.0, out_bounds.1);
            terms.entry(out_bounds.0).or_default().push(args);
        }

        let mut function = IntFunction { signature, terms };
        function.remove_duplicates();
        Ok(function)
    }

    /// Extract an [`IntFunction`] which describes all input points that are uniquely determined
    /// by the current Z3 model and the query (asserted constraints) and all points that are
    /// transitively enforced by current monotonicity constraints.
    fn extract_asserted_monotone_fn_points(
        &self,
        f: &FuncDecl,
        model: &Model,
    ) -> Result<IntFunction, anyhow::Error> {
        // Extract the function points determined by function applications from the assertions
        let mut point_function = self.extract_asserted_fn_points(f, model)?;
        // Relax the function points according to the monotonicity constraints.
        for arg_index in 0..f.arity() {
            if let Some(monotone) = self.is_monotone(f, arg_index) {
                point_function.relax_monotone_argument(arg_index, monotone);
            }
        }

        Ok(point_function)
    }

    /// Like [`Self::extract_asserted_monotone_fn_points`], but extracts points for all requested
    /// functions in a single pass over solver assertions.
    fn extract_asserted_monotone_fn_points_batch(
        &self,
        functions: &[&FuncDecl],
        model: &Model,
    ) -> Result<BTreeMap<String, IntFunction>, anyhow::Error> {
        let mut point_functions = self.extract_asserted_fn_points_batch(functions, model)?;
        for f in functions {
            let point_function = point_functions
                .get_mut(&f.name())
                .expect("Function must exist in the batch result.");

            // Relax the function points according to the monotonicity constraints.
            for arg_index in 0..f.arity() {
                if let Some(monotone) = self.is_monotone(f, arg_index) {
                    point_function.relax_monotone_argument(arg_index, monotone);
                }
            }
        }

        Ok(point_functions)
    }

    /// Extract an [`IntFunction`] which describes all input points that are uniquely determined
    /// by the current Z3 model and a combination of the query and function specifications, including
    /// all points that are transitively enforced by current monotonicity constraints.
    ///
    /// TODO: Currently, this only supports Boolean function specifications.
    fn extract_combined_monotone_fn_points(
        &self,
        f: &FuncDecl,
        model: &Model,
    ) -> Result<IntFunction, anyhow::Error> {
        // Note that since `relax_monotone_argument` used in `extract_asserted_monotone_fn_points` assumes
        // all atoms of the `IntFunction` must be equalities, we need to use it before integrating the
        // specifications into the `IntFunction` (since the specifications may contain inequalities).

        let mut point_function = self.extract_asserted_monotone_fn_points(f, model)?;
        let fn_spec_points = self.extract_spec_monotone_fn_points(f, model)?;
        point_function.extend_fn_points(fn_spec_points);

        Ok(point_function)
    }

    /// Like [`Self::extract_combined_monotone_fn_points`], but extracts points for all requested
    /// functions in a single pass over solver assertions.
    fn extract_combined_monotone_fn_points_batch(
        &self,
        functions: &[&FuncDecl],
        model: &Model,
    ) -> Result<BTreeMap<String, IntFunction>, anyhow::Error> {
        let mut point_functions =
            self.extract_asserted_monotone_fn_points_batch(functions, model)?;
        for f in functions {
            let fn_spec_points = self.extract_spec_monotone_fn_points(f, model)?;
            let point_function = point_functions
                .get_mut(&f.name())
                .expect("Function must exist in the batch result.");
            point_function.extend_fn_points(fn_spec_points);
        }

        Ok(point_functions)
    }
}
