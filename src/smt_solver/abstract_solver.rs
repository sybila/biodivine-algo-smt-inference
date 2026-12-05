use crate::smt_solver::biased_value_propagator::register_value_propagator;
use crate::smt_solver::typed_ast::TypedAst;
use crate::smt_solver::{
    IntAtom, IntFunction, extract_function_applications, extract_function_type_signature,
    model_eval_int_function,
};
use auto_impl::auto_impl;
use log::{info, trace};
use std::collections::{BTreeMap, HashSet};
use z3::ast::{Ast, Bool};
use z3::{FuncDecl, Model, SatResult};

/// The most basic trait implemented by all solvers.
#[auto_impl(Box)]
pub trait AbstractSolver {
    fn assert(&mut self, formula: &Bool);
    fn check(&mut self) -> SatResult;
    fn get_model(&self) -> Option<Model>;
    fn get_assertions(&self) -> Vec<Bool>;
    fn reinitialize(&mut self);

    /// This method can be called *at most once* to provide a list of "biases": suggestions
    /// saying which value the solver should check first for the specified variable. The solver
    /// is free to ignore this suggestion, and the suggestion can be overridden by other
    /// constraints in the SMT query, but providing good initial "hints" can speed up the
    /// search in some instances.
    ///
    /// WARNING: Note that the order of biased variables can influence solver time. Make sure
    /// that for a fixed input, the biases are always given in the same order.
    fn assign_atom_bias(&mut self, biases: &[(Bool, bool)]);

    /// Export the current query in the SMT-LIB format (ending with `(check-sat)`) without
    /// solving it. Fails if the query is not complete before a check (lazy lemmas) or cannot
    /// be exported. Atom biases are never included, since SMT-LIB cannot express them.
    ///
    /// Call it where [`AbstractSolver::check`] would be called, after all constraints and
    /// declarations, later additions are not in the result. Like `check`, it may first assert
    /// deferred constraints and close the declaration phase (in merge mode,
    /// `QuantifiedMonotoneSolver` then rejects `set_monotone` for the handled functions).
    fn to_smt2(&mut self) -> Result<String, anyhow::Error>;

    /// Identify all points (input combinations) that are exactly determined by the current
    /// solver query (collection of asserted constraints) in the provided model and place them
    /// into an [`IntFunction`].
    fn extract_asserted_fn_points(
        &self,
        f: &FuncDecl,
        model: &Model,
    ) -> Result<IntFunction, anyhow::Error> {
        let signature = extract_function_type_signature(f)?;
        let mut terms: BTreeMap<u32, Vec<Vec<IntAtom>>> = BTreeMap::new();
        let mut seen_calls = HashSet::new();

        for assertion in self.get_assertions() {
            for func_call in extract_function_applications(&assertion) {
                if func_call.decl().name() != f.name() {
                    continue;
                }
                if !seen_calls.insert(func_call.clone()) {
                    continue;
                }
                let func_call = TypedAst::try_from(func_call)?;
                let (args, output) = model_eval_int_function(&func_call, model);
                let args = args
                    .into_iter()
                    .enumerate()
                    .map(|(i, val)| IntAtom::eq(i, val))
                    .collect::<Vec<_>>();

                terms.entry(output).or_default().push(args);
            }
        }

        let mut function = IntFunction { signature, terms };
        function.remove_duplicates();
        Ok(function)
    }

    /// Like [`Self::extract_asserted_fn_points`], but extracts points for all requested functions
    /// in a single pass over solver assertions.
    fn extract_asserted_fn_points_batch(
        &self,
        functions: &[&FuncDecl],
        model: &Model,
    ) -> Result<BTreeMap<String, IntFunction>, anyhow::Error> {
        // Prepare output buckets and remember signatures for all requested functions.
        let mut signatures = BTreeMap::new();
        let mut terms = BTreeMap::<String, BTreeMap<u32, Vec<Vec<IntAtom>>>>::new();
        for f in functions {
            let name = f.name();
            signatures.insert(name.clone(), extract_function_type_signature(f)?);
            terms.entry(name).or_default();
        }

        // Scan all assertions once and group unique function applications by function name.
        let mut seen_calls = HashSet::new();
        for assertion in self.get_assertions() {
            for func_call in extract_function_applications(&assertion) {
                let name = func_call.decl().name();
                if !signatures.contains_key(&name) {
                    continue;
                }
                if !seen_calls.insert(func_call.clone()) {
                    continue;
                }

                let func_call = TypedAst::try_from(func_call)?;
                let (args, output) = model_eval_int_function(&func_call, model);
                let args = args
                    .into_iter()
                    .enumerate()
                    .map(|(i, val)| IntAtom::eq(i, val))
                    .collect::<Vec<_>>();

                terms
                    .entry(name)
                    .or_default()
                    .entry(output)
                    .or_default()
                    .push(args);
            }
        }

        // Build canonical IntFunction objects for each function.
        let mut functions = BTreeMap::new();
        for (name, signature) in signatures {
            let terms = terms.remove(&name).unwrap_or_default();
            let mut function = IntFunction { signature, terms };
            function.remove_duplicates();
            functions.insert(name, function);
        }
        Ok(functions)
    }
}

impl AbstractSolver for z3::Solver {
    fn assert(&mut self, formula: &Bool) {
        let simplified = formula.simplify();
        if simplified.ast_eq(Bool::from_bool(true)) {
            trace!("[ignoring tautology assert] {}", formula);
            return;
        }
        trace!("[assert] simplified: {}\noriginal: {}", simplified, formula);
        z3::Solver::assert(self, &simplified);
    }

    fn check(&mut self) -> SatResult {
        z3::Solver::check(self)
    }

    fn get_model(&self) -> Option<Model> {
        z3::Solver::get_model(self)
    }

    fn get_assertions(&self) -> Vec<Bool> {
        z3::Solver::get_assertions(self)
    }

    fn reinitialize(&mut self) {
        let new_solver = z3::Solver::new();
        for assertion in self.get_assertions() {
            new_solver.assert(&assertion);
        }
        *self = new_solver;
    }

    fn assign_atom_bias(&mut self, biases: &[(Bool, bool)]) {
        let biases = biases
            .iter()
            .map(|(a, b)| (a.get_z3_ast(), *b))
            .collect::<Vec<(_, _)>>();
        unsafe {
            register_value_propagator(
                self.get_context().get_z3_context(),
                self.get_z3_solver(),
                &biases,
            )
        }
    }

    fn to_smt2(&mut self) -> Result<String, anyhow::Error> {
        Ok(z3::Solver::to_smt2(self))
    }
}

impl AbstractSolver for z3::Optimize {
    fn assert(&mut self, formula: &Bool) {
        trace!("[assert-optimize] {}", formula);
        z3::Optimize::assert(self, formula);
    }

    fn check(&mut self) -> SatResult {
        z3::Optimize::check(self, &[])
    }

    fn get_model(&self) -> Option<Model> {
        z3::Optimize::get_model(self)
    }

    fn get_assertions(&self) -> Vec<Bool> {
        z3::Optimize::get_assertions(self)
    }

    fn reinitialize(&mut self) {
        // Right now, optimize solver cannot be reinitialized because we don't
        // have a method to get weights of soft assertions.
        // Technically, we might be able to do this by migrating optimization objectives
        // to the new solver, but I'm not sure that's correct.
        // Another alternative would be to make a wrapper around Optimize
        // that will track the weights manually and re-initialize itself based on that.
        unimplemented!();
    }

    fn assign_atom_bias(&mut self, _biases: &[(Bool, bool)]) {
        info!("Atom bias is not implemented for the optimize solver (yet).");
    }

    fn to_smt2(&mut self) -> Result<String, anyhow::Error> {
        anyhow::bail!("SMT-LIB export is not supported for the optimize solver.")
    }
}
