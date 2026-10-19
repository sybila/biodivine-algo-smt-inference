use crate::smt_solver::SolverExtension;
use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::extensions::monotonicity::FunctionMonotonicityRegistry;
use crate::smt_solver::extensions::monotonicity::{
    FunctionMonotonicity, MonotonicityConstraint, MonotonicityExtension,
};
use crate::smt_solver::utils::{TypedAst, extract_function_applications};
use linked_hash_set::LinkedHashSet;
use log::debug;
use std::collections::BTreeMap;
use z3::ast::{Ast, Bool};

/// Monotonicity solver extension implementing the instantiated eager strategy.
///
/// All monotonicity constraints have to be declared using `register_monotonicity` before
/// any assertion.
///
/// Implements the following `SolverExtension` methods:
/// - `on_assert`: Collects new occurrences of functions with at least one registered
///   monotonic argument.
/// - `on_soft_assert`: Same as `on_assert` for soft assertions.
/// - `pre_check`: Eagerly generates all monotonicity lemmas for each function that has
///   at least one registered monotonic argument.
#[derive(Debug, Default)]
pub struct InstantiatedEagerMonotonicity {
    /// Responsible for storing and managing the function monotonicity specifications.
    registry: FunctionMonotonicityRegistry,
    /// Collected occurrences that already have pairwise monotonicity lemmas from previous pre-checks.
    /// Only occurrences of functions with at least one registered monotonic argument are collected.
    occurrences_processed: BTreeMap<FunctionName, LinkedHashSet<TypedAst>>,
    /// Occurrences collected since the last pre-check, waiting for lemmas.
    /// Only occurrences of functions with at least one registered monotonic argument are collected.
    occurrences_new: BTreeMap<FunctionName, LinkedHashSet<TypedAst>>,
    /// Monotonicity lemmas already asserted for a given function.
    /// TODO: At the moment this is unused, may be useful in the future?
    asserted_lemmas: BTreeMap<FunctionName, LinkedHashSet<Bool>>,
}

impl InstantiatedEagerMonotonicity {
    /// For each newly seen application, build lemmas against every application that was already
    /// known before this pre-check round (including other new apps processed earlier in this
    /// batch). Matches the incremental eager strategy in the deprecated instantiated solver.
    ///
    /// Note that the created lemmas do not generate any new occurrences, only reuse the existing ones.
    fn mk_monotonicity_lemmas_for_new_occurrences(
        fn_info: &FunctionMonotonicity,
        new_occurrences: &LinkedHashSet<TypedAst>,
        known_before: &LinkedHashSet<TypedAst>,
    ) -> Vec<Bool> {
        let mut new_lemmas = Vec::new();
        let mut seen_new: Vec<&TypedAst> = Vec::new();

        for new_app in new_occurrences {
            for other_app in known_before.iter().chain(seen_new.iter().copied()) {
                debug!(
                    "Asserting: Monotonicity lemma for {} and {}.",
                    new_app, other_app
                );
                if let Some(lemma) = fn_info.mk_monotonicity_lemma(new_app, other_app) {
                    new_lemmas.push(lemma);
                }
                if let Some(lemma) = fn_info.mk_monotonicity_lemma(other_app, new_app) {
                    new_lemmas.push(lemma);
                }
            }
            seen_new.push(new_app);
        }

        new_lemmas
    }
}

impl MonotonicityExtension for InstantiatedEagerMonotonicity {
    fn register_monotonicity(&mut self, constraint: MonotonicityConstraint) -> anyhow::Result<()> {
        self.registry.register(constraint)
    }

    fn monotonicity_registry(&self) -> &FunctionMonotonicityRegistry {
        &self.registry
    }
}

impl SolverExtension for InstantiatedEagerMonotonicity {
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

            let already_processed = self
                .occurrences_processed
                .get(&name)
                .is_some_and(|set| set.contains(&app));
            if already_processed {
                continue;
            }

            self.occurrences_new.entry(name).or_default().insert(app);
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

    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        let mut lemmas = Vec::new();
        // Generate lemmas for all functions that have at least one registered monotonic argument.
        for fn_info in self.registry.function_data() {
            let name = fn_info.name();
            let Some(new_occurrences) = self.occurrences_new.remove(name) else {
                continue;
            };
            if new_occurrences.is_empty() {
                continue;
            }

            let empty_processed = LinkedHashSet::new();
            let processed = self
                .occurrences_processed
                .get(name)
                .unwrap_or(&empty_processed);
            let new_lemmas = Self::mk_monotonicity_lemmas_for_new_occurrences(
                fn_info,
                &new_occurrences,
                processed,
            );

            self.asserted_lemmas
                .entry(name.to_string())
                .or_default()
                .extend(new_lemmas.iter().cloned());
            lemmas.extend(new_lemmas);

            self.occurrences_processed
                .entry(name.to_string())
                .or_default()
                .extend(new_occurrences);
        }

        Ok(lemmas)
    }
}

#[cfg(test)]
mod test {
    use super::InstantiatedEagerMonotonicity;
    use crate::smt_solver::extensions::monotonicity::test_setup;

    #[test]
    fn test_simple_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_sat::<InstantiatedEagerMonotonicity>()
    }

    #[test]
    fn test_simple_not_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_not_sat::<InstantiatedEagerMonotonicity>()
    }
}
