use super::TrapSpaceExtension;
use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::utils::extract_function_applications;
use crate::smt_solver::{
    DEFAULT_CNF_EXPANSION_CUTOFF, FunctionData, FunctionDataRegistry, MonotoneFnSpec,
    SolverExtension,
};
use linked_hash_set::LinkedHashSet;
use log::info;
use std::collections::BTreeMap;
use std::rc::Rc;
use z3::ast::{Ast, Bool};

/// Enforces the subspace specifications of a [`FunctionDataRegistry`] with eagerly instantiated
/// lemmas (matching the eager monotonicity extension):
///
/// - a *specification lemma* for every application of a function and every non-trivial `up` /
///   `down` variant of its specifications ([`crate::smt_solver::FnSpec::mk_application_lemma`]),
///   asserted in the pre-check after the application is first seen;
/// - a *consistency lemma* for every ordered pair of different specifications of one function,
///   the `up` variant of the first against the `down` variant of the second
///   ([`crate::smt_solver::FnSpec::mk_consistency_lemma`]), all asserted in the first pre-check.
///   Each lemma is asserted as either a list of CNF clauses or as a single disjunction based on
///   the cutoff set by [`Self::set_cnf_expansion_cutoff`].
///   Only these pairs can conflict: two `up` (or two `down`) variants bound the output from the
///   same side. Consistency lemmas are needed because specifications also constrain points that
///   no application mentions: they ensure that a function satisfying all specifications exists.
///
/// The number of specification lemmas is the number of applications times the number of
/// specifications of a function (times two); the number of consistency lemmas is quadratic in
/// the number of specifications. Neither kind of lemma introduces new applications: a
/// specification lemma only contains its own application, a consistency lemma none.
///
/// The `up` / `down` variants are used rather than the specifications themselves because the
/// monotonicity extension only ensures monotonicity between applications, and the decoding relies
/// on the variants.
///
// TODO: The specifications of fully specified update functions are currently asserted separately as
//       quantified formulas (in `SpaceIsTrapSpace` and `UpdateFunctionOnSpace`). We should formally
//       prove that combining them with the instantiation lemmas asserted by this extension is
//       correct.
pub struct InstantiatedEagerTrapSpaces {
    function_data: Rc<FunctionDataRegistry>,
    /// Applications whose specification lemmas were already asserted, per function.
    applications_processed: BTreeMap<FunctionName, LinkedHashSet<Bool>>,
    /// Applications collected since the last pre-check, per function.
    applications_new: BTreeMap<FunctionName, LinkedHashSet<Bool>>,
    /// Whether the consistency lemmas were already generated (in the first pre-check).
    /// Consistency lemmas are generated only once, because they do not depend on the applications.
    consistency_generated: bool,
    /// The largest number of clauses for which a consistency lemma is asserted as its CNF
    /// directly, otherwise as a single disjunction.
    cnf_expansion_cutoff: u64,
}

impl InstantiatedEagerTrapSpaces {
    pub fn new(function_data: Rc<FunctionDataRegistry>) -> Self {
        InstantiatedEagerTrapSpaces {
            function_data,
            applications_processed: BTreeMap::new(),
            applications_new: BTreeMap::new(),
            consistency_generated: false,
            cnf_expansion_cutoff: DEFAULT_CNF_EXPANSION_CUTOFF,
        }
    }

    /// A consistency lemma whose CNF has at most `cutoff` clauses is asserted as that CNF,
    /// directly (one assertion per clause), otherwise as a single disjunction (see
    /// [`crate::smt_solver::FnSpec::mk_consistency_assertions`]). The default is
    /// [`DEFAULT_CNF_EXPANSION_CUTOFF`]. Must be set before the first check.
    pub fn set_cnf_expansion_cutoff(&mut self, cutoff: u64) {
        self.cnf_expansion_cutoff = cutoff;
    }

    /// The functions that have at least one specification, ordered by name.
    fn specified_functions(&self) -> impl Iterator<Item = &FunctionData> {
        self.function_data
            .functions()
            .filter(|function| function.has_specifications())
    }

    /// The consistency lemmas for all ordered pairs of different specifications of `function`.
    ///
    /// Each lemma is returned as a list of its assertions. Lemmas that trivially hold (no
    /// assertions needed) are left out.
    fn mk_consistency_lemmas(function: &FunctionData, cnf_expansion_cutoff: u64) -> Vec<Vec<Bool>> {
        let specifications = function.specifications().collect::<Vec<_>>();
        let mut lemmas = Vec::new();
        for (i, first) in specifications.iter().enumerate() {
            for (j, second) in specifications.iter().enumerate() {
                // A specification is consistent with itself if its output interval is not empty,
                // which holds since no space is empty (`low <= high`). Asserting it would not even
                // be valid in general: for an empty box, the variants' boxes can still intersect.
                if i != j {
                    let lemma_assertions =
                        Self::mk_consistency_lemma(first, second, cnf_expansion_cutoff);
                    if !lemma_assertions.is_empty() {
                        lemmas.push(lemma_assertions);
                    }
                }
            }
        }
        lemmas
    }

    /// The assertions for the consistency lemma between the `up` variant of `first` and the `down`
    /// variant of `second`, or none if it always holds trivially.
    ///
    /// The lemma is trivially true if either one of the variants is trivial (its output is
    /// unconstrained), or their input intervals cannot overlap. Both checks are syntactic, so they
    /// mainly matter for constant (propagated) bounds.
    fn mk_consistency_lemma(
        first: &MonotoneFnSpec,
        second: &MonotoneFnSpec,
        cnf_expansion_cutoff: u64,
    ) -> Vec<Bool> {
        let (up, down) = (first.up(), second.down());
        if up.has_trivial_output_interval() || down.has_trivial_output_interval() {
            return Vec::new();
        }
        if !up.can_have_overlap_inputs(down) {
            return Vec::new();
        }
        up.mk_consistency_assertions(down, cnf_expansion_cutoff)
    }

    /// The specification lemmas of `application` against every non-trivial variant of the
    /// specifications of `function`.
    fn mk_specification_lemmas(function: &FunctionData, application: &Bool) -> Vec<Bool> {
        function
            .specifications()
            .flat_map(|specification| [specification.up(), specification.down()])
            .filter(|variant| !variant.has_trivial_output_interval())
            .map(|variant| variant.mk_application_lemma(application))
            .collect()
    }
}

impl TrapSpaceExtension for InstantiatedEagerTrapSpaces {}

impl SolverExtension for InstantiatedEagerTrapSpaces {
    fn on_assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        for application in extract_function_applications(formula) {
            let name = application.decl().name();
            let has_specifications = self
                .function_data
                .get(&name)
                .is_some_and(|function| function.has_specifications());

            // Skip applications of functions without specifications, they do not need any lemmas.
            if !has_specifications {
                continue;
            }

            // Boolean only: functions with specifications are Boolean.
            let application = application
                .as_bool()
                .expect("Correctness violation: Functions with specifications are Boolean.");

            // If the application is new, save it for the next pre-check.
            let processed = self
                .applications_processed
                .get(&name)
                .is_some_and(|it| it.contains(&application));
            if !processed {
                self.applications_new
                    .entry(name)
                    .or_default()
                    .insert_if_absent(application);
            }
        }
        Ok(())
    }

    fn on_soft_assert(
        &mut self,
        formula: &Bool,
        _class: u32,
        _weight: &num_rational::BigRational,
    ) -> anyhow::Result<()> {
        // As for monotonicity: applications in soft assertions also get (hard) lemmas, under
        // every soft constraint strategy.
        self.on_assert(formula)
    }

    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        let mut lemmas = Vec::new();

        // Generate all consistency lemmas once (they do not depend on the applications).
        if !self.consistency_generated {
            self.consistency_generated = true;
            let cutoff = self.cnf_expansion_cutoff;
            let mut consistency_lemmas = 0;
            for function in self.specified_functions() {
                for assertions in Self::mk_consistency_lemmas(function, cutoff) {
                    consistency_lemmas += 1;
                    lemmas.extend(assertions);
                }
            }
            if consistency_lemmas > 0 {
                info!(
                    "Trap spaces: {consistency_lemmas} consistency lemma(s) generated, as {} assertion(s).",
                    lemmas.len()
                );
            }
        }

        // Generate specification lemmas for the new applications (since the last pre-check).
        let mut specification_lemmas = 0;
        for function in self.function_data.functions() {
            let name = function.name();
            let Some(applications) = self.applications_new.remove(name) else {
                continue;
            };

            for application in &applications {
                let new_lemmas = Self::mk_specification_lemmas(function, application);
                specification_lemmas += new_lemmas.len();
                lemmas.extend(new_lemmas);
            }
            // Mark the applications as processed, so that they are not processed again.
            self.applications_processed
                .entry(name.to_string())
                .or_default()
                .extend(applications);
        }

        if specification_lemmas > 0 {
            info!("Trap spaces: {specification_lemmas} specification lemma(s) generated.");
        }

        Ok(lemmas)
    }
}

#[cfg(test)]
mod tests {
    use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
    use crate::smt_solver::extensions::trap_spaces::test_setup;

    #[test]
    fn specification_lemmas_use_the_variants() -> anyhow::Result<()> {
        test_setup::assert_specification_lemmas_use_the_variants(
            MonotonicityEncoding::InstantiatedEager,
        )
    }

    #[test]
    fn consistency_lemmas_reject_conflicting_specifications() -> anyhow::Result<()> {
        test_setup::assert_consistency_lemmas_reject_conflicting_specifications(
            MonotonicityEncoding::InstantiatedEager,
        )
    }
}
