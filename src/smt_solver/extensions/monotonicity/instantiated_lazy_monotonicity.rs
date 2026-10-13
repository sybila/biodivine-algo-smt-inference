use crate::deprecated::smt_solver::extract_function_applications;

use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::extensions::monotonicity::FunctionMonotonicityRegistry;
use crate::smt_solver::extensions::monotonicity::{MonotonicityConstraint, MonotonicityExtension};
use biodivine_algo_smt_inference::deprecated::smt_solver::typed_ast::TypedAst;
use biodivine_algo_smt_inference::smt_solver::SolverExtension;
use linked_hash_set::LinkedHashSet;
use std::collections::BTreeMap;
use z3::Model;
use z3::ast::{Ast, Bool};

/// Monotonicity solver extension implementing the instantiated lazy strategy.
///
/// All monotonicity constraints have to be declared using `register_monotonicity` before first
/// occurance in an assertion.
///
/// Implements the following `SolverExtension` methods:
/// - `on_assert`: Collects new occurrences of functions with at least one registered
///   monotonic argument.
/// - `on_soft_assert`: Same as `on_assert` for soft assertions.
/// - `post_check`: Generates all monotonicity lemmas that are broken by the current model.
///
/// TODO: There is currently no "reinitialization" for this solver extension (as we had
///       before with the `force_lazy_reinitialization` flag in the `InstantiatedMonotoneSolver`).
///       This should probably be added to the `Solver` struct directly but let's see.
#[derive(Debug, Default)]
pub struct InstantiatedLazyMonotonicity {
    /// Responsible for storing and managing the function monotonicity specifications.
    registry: FunctionMonotonicityRegistry,
    /// Collected occurrences of functions with at least one registered monotonic argument.
    occurrences: BTreeMap<FunctionName, LinkedHashSet<TypedAst>>,
    /// Monotonicity lemmas already asserted for a given function.
    /// TODO: At the moment this is unused, may be useful in the future?
    asserted_lemmas: BTreeMap<FunctionName, LinkedHashSet<Bool>>,
}

impl MonotonicityExtension for InstantiatedLazyMonotonicity {
    fn register_monotonicity(&mut self, constraint: MonotonicityConstraint) -> anyhow::Result<()> {
        self.registry.register(constraint)
    }
}

impl SolverExtension for InstantiatedLazyMonotonicity {
    fn on_assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        // Lock registrations: monotonicity must be declared before the first assertion.
        // TODO: Maybe we can freeze later (at the first pre-check) or per-function?
        //       However, we need to be careful not to redundantly collect occurences of functions
        //       without monotonicity declarations.
        self.registry.freeze();

        for app in extract_function_applications(formula) {
            let name = app.decl().name();
            if !self.registry.contains(&name) {
                // Skip occurrences of functions that are not registered for monotonicity.
                continue;
            }

            let app = TypedAst::try_from(app).expect(
                "Correctness violation: assert `{formula}` admits function with invalid type.",
            );

            self.occurrences.entry(name).or_default().insert(app);
        }
        Ok(())
    }

    fn on_soft_assert(
        &mut self,
        formula: &Bool,
        _class: u32,
        _weight: &num_rational::BigRational,
    ) -> anyhow::Result<()> {
        // TODO: Add conditional bound assertions for soft assertions instead?
        //       Currently, even if the soft assertion strategy is `IGNORED`, the occurrences in
        //       the formula still gets hard bounds asserted (which is still correct but maybe inefficient).
        self.on_assert(formula)
    }

    fn post_check(&mut self, model: &Model) -> anyhow::Result<Vec<Bool>> {
        let mut lemmas = Vec::new();
        // For each function, return list of broken monotonicity lemmas
        for fn_info in self.registry.function_data() {
            let name = fn_info.name();
            if let Some(occurrences) = self.occurrences.get(name) {
                let new_lemmas = fn_info.generate_broken_monotonicity_lemmas(model, occurrences);

                self.asserted_lemmas
                    .entry(name.to_string())
                    .or_default()
                    .extend(new_lemmas.iter().cloned());
                lemmas.extend(new_lemmas);
            }
        }

        Ok(lemmas)
    }
}

#[cfg(test)]
mod test {
    use super::InstantiatedLazyMonotonicity;
    use crate::smt_solver::extensions::monotonicity::test_setup;

    #[test]
    fn test_simple_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_sat::<InstantiatedLazyMonotonicity>()
    }

    #[test]
    fn test_simple_not_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_not_sat::<InstantiatedLazyMonotonicity>()
    }
}
