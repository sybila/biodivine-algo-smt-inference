use super::TrapSpaceExtension;
use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::utils::extract_function_applications;
use crate::smt_solver::{FunctionData, FunctionDataRegistry, MonotoneFnSpec, SolverExtension};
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
// TODO: Skip consistency pairs that cannot conflict syntactically (disjoint boxes, or outputs that
//       cannot be disjoint), and expand small consistency lemmas to CNF, as the deprecated solver
//       did. Both mainly help once the bounds of spaces are propagated to constants.
pub struct InstantiatedEagerTrapSpaces {
    function_data: Rc<FunctionDataRegistry>,
    /// Applications whose specification lemmas were already asserted, per function.
    applications_processed: BTreeMap<FunctionName, LinkedHashSet<Bool>>,
    /// Applications collected since the last pre-check, per function.
    applications_new: BTreeMap<FunctionName, LinkedHashSet<Bool>>,
    /// Whether the consistency lemmas were already generated (in the first pre-check).
    /// Consistency lemmas are generated only once, because they do not depend on the applications.
    consistency_generated: bool,
}

impl InstantiatedEagerTrapSpaces {
    pub fn new(function_data: Rc<FunctionDataRegistry>) -> Self {
        InstantiatedEagerTrapSpaces {
            function_data,
            applications_processed: BTreeMap::new(),
            applications_new: BTreeMap::new(),
            consistency_generated: false,
        }
    }

    /// The functions that have at least one specification, ordered by name.
    fn specified_functions(&self) -> impl Iterator<Item = &FunctionData> {
        self.function_data
            .functions()
            .filter(|function| function.has_specifications())
    }

    /// The consistency lemmas of all ordered pairs of different specifications of `function`.
    fn mk_consistency_lemmas(function: &FunctionData) -> Vec<Bool> {
        let specifications = function.specifications().collect::<Vec<_>>();
        let mut lemmas = Vec::new();
        for (i, first) in specifications.iter().enumerate() {
            for (j, second) in specifications.iter().enumerate() {
                // A specification is consistent with itself if its output interval is not empty,
                // which `SpaceIsTrapSpace` ensures (`low <= high`).
                if i != j
                    && let Some(lemma) = Self::mk_consistency_lemma(first, second)
                {
                    lemmas.push(lemma);
                }
            }
        }
        lemmas
    }

    /// The consistency lemma of the `up` variant of `first` and the `down` variant of `second`,
    /// or `None` if one of them is trivial (i.e., the output is unconstrained, so the lemma then
    /// always holds).
    fn mk_consistency_lemma(first: &MonotoneFnSpec, second: &MonotoneFnSpec) -> Option<Bool> {
        let (up, down) = (first.up(), second.down());
        if up.has_trivial_output_interval() || down.has_trivial_output_interval() {
            return None;
        }
        Some(up.mk_consistency_lemma(down))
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
            for function in self.specified_functions() {
                lemmas.extend(Self::mk_consistency_lemmas(function));
            }
            info!(
                "Trap spaces: {} consistency lemma(s) generated.",
                lemmas.len()
            );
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
    use super::InstantiatedEagerTrapSpaces;
    use crate::smt_solver::utils::Monotonicity;
    use crate::smt_solver::{
        FnSpec, FunctionData, FunctionDataRegistry, SoftConstraintStrategy, Solver,
    };
    use std::rc::Rc;
    use z3::ast::Bool;
    use z3::{FuncDecl, Sort};

    /// A solver with the extension for `f(x)`, positive in `x`, with the given specifications
    /// (each a constant input `x` and a constant output).
    fn mk_solver(specifications: &[(bool, bool)]) -> anyhow::Result<(Solver, FuncDecl)> {
        let mk_f = || FuncDecl::new("f", &[&Sort::bool()], &Sort::bool());

        let mut data = FunctionData::new(mk_f(), vec![(0, 1)], (0, 1))?;
        data.set_monotonicity(0, Monotonicity::Positive)?;

        for (input, output) in specifications {
            let (input, output) = (Bool::from_bool(*input), Bool::from_bool(*output));
            data.add_specification(FnSpec::new(
                vec![(input.clone(), input)],
                (output.clone(), output),
            ))?;
        }

        let mut functions = FunctionDataRegistry::default();
        functions.declare(data)?;

        let extension = InstantiatedEagerTrapSpaces::new(Rc::new(functions));
        let solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![Box::new(extension)])?;
        Ok((solver, mk_f()))
    }

    #[test]
    fn specification_lemmas_use_the_variants() -> anyhow::Result<()> {
        // "`f(0) = 1`" and `f` positive, so its `up` variant forces `f(1) = 1` as well.
        let (mut solver, f) = mk_solver(&[(false, true)])?;
        let f_1 = f.apply(&[&Bool::from_bool(true)]).as_bool().unwrap();
        solver.assert(&f_1.not())?;
        assert!(solver.check()?.is_none());
        Ok(())
    }

    #[test]
    fn consistency_lemmas_reject_conflicting_specifications() -> anyhow::Result<()> {
        // "`f(0) = 1`" and "`f(1) = 0`" contradict a positive `f`, without any application.
        let (mut solver, _) = mk_solver(&[(false, true), (true, false)])?;
        assert!(solver.check()?.is_none());

        // Either one alone is satisfiable.
        let (mut solver, _) = mk_solver(&[(false, true)])?;
        assert!(solver.check()?.is_some());
        Ok(())
    }
}
