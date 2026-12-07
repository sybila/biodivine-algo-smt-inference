use super::MonotonicityExtension;
use super::lemma_generation::generate_broken_monotonicity_lemmas;
use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::utils::{TypedAst, extract_function_applications};
use crate::smt_solver::{FunctionDataRegistry, SolverExtension};

use linked_hash_set::LinkedHashSet;
use log::info;
use std::collections::BTreeMap;
use std::rc::Rc;
use z3::Model;
use z3::ast::{Ast, Bool};

/// Monotonicity solver extension implementing the instantiated lazy strategy.
///
/// Enforces the monotonicity of arguments declared in its [`FunctionDataRegistry`].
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
#[derive(Debug)]
pub struct InstantiatedLazyMonotonicity {
    /// The functions with their monotone arguments.
    function_data: Rc<FunctionDataRegistry>,
    /// Collected occurrences of functions with at least one registered monotonic argument.
    occurrences: BTreeMap<FunctionName, LinkedHashSet<TypedAst>>,
    /// Monotonicity lemmas already asserted for a given function.
    /// TODO: At the moment this is unused, may be useful in the future?
    asserted_lemmas: BTreeMap<FunctionName, LinkedHashSet<Bool>>,
}

impl InstantiatedLazyMonotonicity {
    pub fn new(function_data: Rc<FunctionDataRegistry>) -> Self {
        InstantiatedLazyMonotonicity {
            function_data,
            occurrences: BTreeMap::new(),
            asserted_lemmas: BTreeMap::new(),
        }
    }
}

impl MonotonicityExtension for InstantiatedLazyMonotonicity {}

impl SolverExtension for InstantiatedLazyMonotonicity {
    fn on_assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        for app in extract_function_applications(formula) {
            let name = app.decl().name();
            if !self.function_data.has_monotone_arguments(&name) {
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
        for fn_info in self.function_data.monotone_functions() {
            let name = fn_info.name();
            if let Some(occurrences) = self.occurrences.get(name) {
                let new_lemmas = generate_broken_monotonicity_lemmas(fn_info, model, occurrences);

                self.asserted_lemmas
                    .entry(name.to_string())
                    .or_default()
                    .extend(new_lemmas.iter().cloned());
                lemmas.extend(new_lemmas);
            }
        }

        if !lemmas.is_empty() {
            info!(
                "Monotonicity: the model violates {} lemma(s).",
                lemmas.len()
            );
        }
        Ok(lemmas)
    }
}

#[cfg(test)]
mod test {
    use crate::smt_solver::extensions::monotonicity::{MonotonicityEncoding, test_setup};

    #[test]
    fn test_simple_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_sat(MonotonicityEncoding::InstantiatedLazy)
    }

    #[test]
    fn test_simple_not_sat() -> anyhow::Result<()> {
        test_setup::assert_simple_not_sat(MonotonicityEncoding::InstantiatedLazy)
    }
}
