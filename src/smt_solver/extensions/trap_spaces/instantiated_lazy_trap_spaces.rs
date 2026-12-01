use super::TrapSpaceExtension;
use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::utils::{
    EvaluatedAppTable, EvaluatedSpecTable, TypedAst, build_app_table, build_spec_table,
    extract_function_applications,
};
use crate::smt_solver::{
    DEFAULT_CNF_EXPANSION_CUTOFF, FnSpec, FunctionData, FunctionDataRegistry, SolverExtension,
};
use linked_hash_set::LinkedHashSet;
use log::info;
use std::collections::BTreeMap;
use std::rc::Rc;
use z3::Model;
use z3::ast::{Ast, Bool};

/// Enforces the subspace specifications of a [`FunctionDataRegistry`] with lazily instantiated
/// lemmas (matching the lazy monotonicity extension). The lemmas are the same as in the eager
/// version, but each `post_check` only asserts the ones the model violates:
///
/// - a *specification lemma* of an application and an `up` (`down`) specification variant if it
///   forces the output `1` (`0`), the arguments of the application lie in its box, and the
///   application evaluates to `0` (`1`);
/// - a *consistency lemma* of the `up` variant of one specification and the `down` variant of a
///   different one if the first forces `1`, the second forces `0`, and their boxes intersect.
///
/// The applications and variants are evaluated once per round and grouped into lookup tables, so
/// that rows evaluating to the same values are checked together instead of comparing every pair
/// of applications and specifications. Specification variants whose output is `[0, 1]` in the
/// model cannot conflict and are left out. A model passes only if it violates none of these
/// lemmas: every round asserts the violated ones (or, with deferral, at least the violated
/// specification lemmas).
///
/// The solver stops a post-check round at the first extension that returns lemmas, so these
/// lemmas are only checked in rounds where the lazy monotonicity extension (which runs before
/// this one) adds none.
///
/// By default, consistency lemmas are deferred (see [`Self::set_defer_consistency_lemmas`]).
/// A violated consistency lemma is asserted as either a list of CNF clauses (one assertion per
/// clause) or a single disjunction, based on the cutoff set by [`Self::set_cnf_expansion_cutoff`].
///
// TODO: The specifications of fully specified update functions are currently asserted separately as
//       quantified formulas (in `SpaceIsTrapSpace` and `UpdateFunctionOnSpace`). We should formally
//       prove that combining them with the instantiation lemmas asserted by this extension is
//       correct.
pub struct InstantiatedLazyTrapSpaces {
    function_data: Rc<FunctionDataRegistry>,
    /// The applications of functions with specifications, per function.
    applications: BTreeMap<FunctionName, LinkedHashSet<TypedAst>>,
    /// Whether the consistency lemmas of a function are only generated in rounds when no
    /// specification lemmas are violated anymore.
    defer_consistency_lemmas: bool,
    /// The largest number of clauses for which a consistency lemma is asserted as its CNF
    /// directly, otherwise as a single disjunction.
    cnf_expansion_cutoff: u64,
}

impl InstantiatedLazyTrapSpaces {
    pub fn new(function_data: Rc<FunctionDataRegistry>) -> Self {
        InstantiatedLazyTrapSpaces {
            function_data,
            applications: BTreeMap::new(),
            defer_consistency_lemmas: true,
            cnf_expansion_cutoff: DEFAULT_CNF_EXPANSION_CUTOFF,
        }
    }

    /// If `defer` is `true` (the default), the violated consistency lemmas of a function are only
    /// generated in a round that generates no specification lemmas for it, i.e., once the model
    /// agrees with the specifications at every application (and monotonicity, which is checked in
    /// earlier rounds). Only the points that no application mentions can then still conflict.
    ///
    /// Either way, a model only passes if it violates no lemma.
    pub fn set_defer_consistency_lemmas(&mut self, defer: bool) {
        self.defer_consistency_lemmas = defer;
    }

    /// A consistency lemma whose CNF has at most `cutoff` clauses is asserted as that CNF,
    /// directly (one assertion per clause), otherwise as a single disjunction (see
    /// [`crate::smt_solver::FnSpec::mk_consistency_assertions`]). The default is
    /// [`DEFAULT_CNF_EXPANSION_CUTOFF`]. A change applies from the next post-check round.
    pub fn set_cnf_expansion_cutoff(&mut self, cutoff: u64) {
        self.cnf_expansion_cutoff = cutoff;
    }
}

/// Lazily generate all specification and consistency lemmas of `function` violated in `model`
/// (in this order), building the application and specification lookup tables only once. With
/// `defer_consistency_lemmas`, the consistency lemmas are only generated if there are no
/// specification lemmas in that round. Each consistency lemma is returned as a list of its
/// assertions (see `cnf_expansion_cutoff` of [`FnSpec::mk_consistency_assertions`]).
fn lazily_generate_lemmas(
    function: &FunctionData,
    applications: &LinkedHashSet<TypedAst>,
    model: &Model,
    defer_consistency_lemmas: bool,
    cnf_expansion_cutoff: u64,
) -> (Vec<Bool>, Vec<Vec<Bool>>) {
    let app_table = build_app_table(applications, model);
    let spec_table = build_spec_table(function, model);
    let spec_lemmas = lazily_generate_specification_lemmas(&app_table, &spec_table);
    let consistency_lemmas = if spec_lemmas.is_empty() || !defer_consistency_lemmas {
        lazily_generate_consistency_lemmas(&spec_table, cnf_expansion_cutoff)
    } else {
        Vec::new()
    };
    (spec_lemmas, consistency_lemmas)
}

/// Generate the specification lemmas violated by the applications in `app_table`.
fn lazily_generate_specification_lemmas(
    app_table: &EvaluatedAppTable,
    spec_table: &EvaluatedSpecTable,
) -> Vec<Bool> {
    // Only check pairs where the application output falls outside the specification bounds:
    // specs requiring 0 vs applications producing 1, and specs requiring 1 vs applications
    // producing 0.
    let mut lemmas = Vec::new();

    if let Some(zero_specs) = spec_table.get(&(0, 0))
        && let Some(one_apps) = app_table.get(&1)
    {
        lemmas.extend(generate_specification_lemmas_if_violated(
            zero_specs, one_apps,
        ));
    }

    if let Some(one_specs) = spec_table.get(&(1, 1))
        && let Some(zero_apps) = app_table.get(&0)
    {
        lemmas.extend(generate_specification_lemmas_if_violated(
            one_specs, zero_apps,
        ));
    }

    lemmas
}

/// Generate the consistency lemmas violated by pairs of specifications in `spec_table`.
///
/// Each lemma is returned as a list of its assertions. Lemmas that trivially hold (no assertions
/// needed) are left out.
fn lazily_generate_consistency_lemmas(
    spec_table: &EvaluatedSpecTable,
    cnf_expansion_cutoff: u64,
) -> Vec<Vec<Bool>> {
    // Only compare variants with disjoint singleton outputs: (1,1) vs (0,0), i.e., an `up`
    // variant against a `down` variant. The specs with output [0,1] cannot conflict and are
    // ignored.
    let mut lemmas = Vec::new();
    let (Some(zero_rows), Some(one_rows)) = (spec_table.get(&(0, 0)), spec_table.get(&(1, 1)))
    else {
        return lemmas;
    };

    for (one_input_row, one_specs) in one_rows {
        for (zero_input_row, zero_specs) in zero_rows {
            // Compare the input bounds of the two classes of specifications that evaluate to the
            // same values. Only if the input bounds intersect, we need to generate a consistency
            // lemma.
            let inputs_intersect =
                one_input_row
                    .iter()
                    .zip(zero_input_row)
                    .all(|(one_bounds, zero_bounds)| {
                        boolean_value_bounds_intersect_in_model(*one_bounds, *zero_bounds)
                    });
            if !inputs_intersect {
                continue;
            }

            // For all pairs of specifications that evaluate to the same (conflicting) values, we
            // generate a consistency lemma (using their symbolic atoms).
            //
            // The `up` and `down` variants of one specification are never paired here: in a
            // model, that would require its output interval to be empty (`low = 1`, `high = 0`),
            // which no space has (`low <= high`).
            for one_spec in one_specs {
                for zero_spec in zero_specs {
                    let lemma_assertions =
                        one_spec.mk_consistency_assertions(zero_spec, cnf_expansion_cutoff);
                    if !lemma_assertions.is_empty() {
                        lemmas.push(lemma_assertions);
                    }
                }
            }
        }
    }

    lemmas
}

/// Generate specification lemmas for every function application row whose evaluated args fall
/// within the input bounds of a specification, and the application output falls outside the
/// specification bounds.
///
/// This should be only called after some filtering of trivial non-conflicting cases. See
/// [`lazily_generate_specification_lemmas`] for more details.
fn generate_specification_lemmas_if_violated(
    spec_rows: &BTreeMap<Vec<(u32, u32)>, Vec<&FnSpec>>,
    app_rows: &BTreeMap<Vec<u32>, Vec<TypedAst>>,
) -> Vec<Bool> {
    let mut lemmas = Vec::new();

    for (arg_bounds, fn_specs) in spec_rows {
        for (args, applications) in app_rows {
            // Ignore applications that do not evaluate to the same values as the specification.
            if !args
                .iter()
                .zip(arg_bounds)
                .all(|(arg, (low, high))| low <= arg && arg <= high)
            {
                continue;
            }

            // For all specifications that evaluate to the same values and all applications that
            // evaluate to the same values, we generate a specification lemma (using their
            // symbolic atoms).
            for fn_spec in fn_specs {
                for app in applications {
                    // Boolean only: functions with specifications are Boolean.
                    let app = app.as_bool().expect(
                        "Correctness violation: Functions with specifications are Boolean.",
                    );
                    lemmas.push(fn_spec.mk_application_lemma(app));
                }
            }
        }
    }

    lemmas
}

/// Whether two evaluated Boolean intervals intersect: both contain `0`, or both contain `1`.
fn boolean_value_bounds_intersect_in_model(
    (low, high): (u32, u32),
    (other_low, other_high): (u32, u32),
) -> bool {
    (low == 0 && other_low == 0) || (high == 1 && other_high == 1)
}

impl TrapSpaceExtension for InstantiatedLazyTrapSpaces {}

impl SolverExtension for InstantiatedLazyTrapSpaces {
    fn on_assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        // Collect all applications of functions with specifications.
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

            let application = TypedAst::try_from(application)
                .expect("Correctness violation: Function application with an invalid type.");
            self.applications
                .entry(name)
                .or_default()
                .insert_if_absent(application);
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

    fn post_check(&mut self, model: &Model) -> anyhow::Result<Vec<Bool>> {
        let empty = LinkedHashSet::new();
        let mut lemmas = Vec::new();
        let (mut new_spec_lemmas, mut new_consistency_lemmas) = (0, 0);
        let mut consistency_assertions = 0;
        for function in self.function_data.functions() {
            // Skip functions without specifications, they do not need any lemmas.
            if !function.has_specifications() {
                continue;
            }

            // A function without applications still needs its consistency lemmas.
            let applications = self.applications.get(function.name()).unwrap_or(&empty);
            let (spec_lemmas, consistency_lemmas) = lazily_generate_lemmas(
                function,
                applications,
                model,
                self.defer_consistency_lemmas,
                self.cnf_expansion_cutoff,
            );
            new_spec_lemmas += spec_lemmas.len();
            new_consistency_lemmas += consistency_lemmas.len();
            lemmas.extend(spec_lemmas);
            for lemma_assertions in consistency_lemmas {
                consistency_assertions += lemma_assertions.len();
                lemmas.extend(lemma_assertions);
            }
        }

        if new_spec_lemmas > 0 {
            info!("Trap spaces: the model violates {new_spec_lemmas} specification lemma(s).");
        }
        if new_consistency_lemmas > 0 {
            info!(
                "Trap spaces: the model violates {new_consistency_lemmas} consistency lemma(s), as {consistency_assertions} assertion(s)."
            );
        }
        Ok(lemmas)
    }
}

#[cfg(test)]
mod tests {
    use super::lazily_generate_lemmas;
    use crate::smt_solver::DEFAULT_CNF_EXPANSION_CUTOFF;
    use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
    use crate::smt_solver::extensions::trap_spaces::test_setup;
    use crate::smt_solver::utils::TypedAst;
    use linked_hash_set::LinkedHashSet;
    use z3::ast::Bool;

    #[test]
    fn specification_lemmas_use_the_variants() -> anyhow::Result<()> {
        test_setup::assert_specification_lemmas_use_the_variants(
            MonotonicityEncoding::InstantiatedLazy,
        )
    }

    #[test]
    fn consistency_lemmas_reject_conflicting_specifications() -> anyhow::Result<()> {
        test_setup::assert_consistency_lemmas_reject_conflicting_specifications(
            MonotonicityEncoding::InstantiatedLazy,
        )
    }

    #[test]
    fn deferral_postpones_the_consistency_lemmas() -> anyhow::Result<()> {
        // The conflicting specifications "`f(0) = 1`" and "`f(1) = 0`" of a positive `f`, and a
        // model with `f(1) = 1`: it violates a specification lemma and a consistency lemma.
        let function = test_setup::mk_function_data(&[(false, true), (true, false)])?;
        let f_1 = test_setup::mk_f().apply(&[&Bool::from_bool(true)]);
        let solver = z3::Solver::new();
        solver.assert(f_1.as_bool().unwrap());
        assert_eq!(solver.check(), z3::SatResult::Sat);
        let model = solver.get_model().unwrap();
        let applications = LinkedHashSet::from_iter([TypedAst::try_from(f_1)?]);

        // With deferral, only the specification lemma; without, both.
        for (defer, consistency_count) in [(true, 0), (false, 1)] {
            let (specification, consistency) = lazily_generate_lemmas(
                &function,
                &applications,
                &model,
                defer,
                DEFAULT_CNF_EXPANSION_CUTOFF,
            );
            assert_eq!(specification.len(), 1);
            assert_eq!(consistency.len(), consistency_count);
        }
        Ok(())
    }
}
