use crate::smt_solver::function_space_specification::boolean_value_bounds_intersect_in_model;
use crate::smt_solver::typed_ast::{AstType, TypedAst};
use crate::smt_solver::{
    AbstractBoundedIntSolver, AbstractMonotoneSolver, AbstractOptimizeSolver, AbstractSolver,
    FnSpec, MonotoneFnSpec, Monotonicity, extract_function_applications,
    extract_function_type_signature, model_eval_fn_spec_args, model_eval_fn_spec_output,
    model_eval_int_function,
};
use linked_hash_set::LinkedHashSet;
use log::{debug, info};
use num_rational::BigRational;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;
use z3::ast::{Ast, Bool, Dynamic};
use z3::{FuncDecl, Model, SatResult, Symbol};

type FunctionName = String;
// Maps evaluated output values to the corresponding evaluated input vectors and
// function applications that produce that input-output combination.
type EvaluatedAppTable = BTreeMap<u32, BTreeMap<Vec<u32>, Vec<TypedAst>>>;
// Maps evaluated output bounds to the corresponding evaluated input bounds and
// function-space specifications that produce that input-output combination.
type EvaluatedSpecTable<'a> = BTreeMap<(u32, u32), BTreeMap<Vec<(u32, u32)>, Vec<&'a FnSpec>>>;

/// The reason why the lazy solver cannot export its query (see [`AbstractSolver::to_smt2`]).
pub const LAZY_EXPORT_ERROR: &str = "The lazy solver (`instantiated-lazy`) does not support SMT-LIB query export: its query is incomplete, because its lemmas are only built iteratively from the models of successive checks. Use `instantiated-eager` or a quantified strategy instead.";

pub struct InstantiatedMonotoneSolver<INNER: AbstractSolver> {
    inner: INNER,
    /// Indicates that the solver should add all monotonicity, specification, and consistency lemmas
    /// lazily during solving.
    lazy_lemma_creation: bool,
    /// Indicate that when doing lazy lemma creation, the solver should re-initialize itself
    /// after each iteration to clean up the stale solver state.
    ///
    /// Note that in most instances, this should not be necessary and should not improve
    /// performance, but there can be edge cases where reinitialization does help.
    force_lazy_reinitialization: bool,
    /// If `true`, the solver should defer creation of consistency lemmas until existing
    /// monotonicity and specification lemmas are already satisfied. Has no effect when
    /// `lazy_lemma_creation` is `false`. Recommended default setting when lazy lemma
    /// creation is enabled is `true`.
    defer_lazy_consistency_lemmas: bool,
    /// When the CNF expansion exceeds this amount, just emit normal monotonicity lemma.
    cnf_expansion_cutoff: u64,
    /// Indicates which functions already appeared in existing ordinary assertions (monotonicity and function
    /// specifications must be declared before the function first appears in an ordinary assertion).
    has_asserted: BTreeSet<FunctionName>,
    /// For each function, stores internal info about function applications, monotonicity, and function
    /// specifications. An entry is created when monotonicity and/or function space specifications are
    /// declared.
    function_info: BTreeMap<FunctionName, FunctionMonotonicityData>,
}

/// Stores internal info about function occurences, monotonicity, and function specifications
/// for one of the uninterpreted functions. This data is created when monotonicity and/or function
/// space specifications are declared.
#[derive(Clone)]
struct FunctionMonotonicityData {
    name: FunctionName,
    // Type signature of the function.
    signature: (Vec<AstType>, AstType),
    // Stores function arguments that are declared as monotone.
    monotone_arguments: BTreeMap<usize, Monotonicity>,
    // Stores all unique occurrences of this function (should all be the same type).
    occurrences: LinkedHashSet<TypedAst>,
    /// Function space specifications for this function. These are already extended with
    /// monotone argument relaxations.
    space_specifications: LinkedHashSet<MonotoneFnSpec>,
    // Count of monotonicity lemmas already asserted for this function.
    monotonicity_lemma_count: usize,
    // Count of specification lemmas already asserted for this function.
    specification_lemma_count: usize,
    // Count of consistency lemmas already asserted for this function.
    consistency_lemma_count: usize,
    // Count of assertions of the consistency lemmas already asserted for this function.
    // This may differ from the number of consistency lemmas generated, because some lemmas
    // may be broken down and asserted as multiple assertions (e.g. as CNF clauses).
    consistency_assertion_count: usize,
}

impl FunctionMonotonicityData {
    /// Returns true if this function has any declared monotone arguments.
    fn has_monotonicity(&self) -> bool {
        !self.monotone_arguments.is_empty()
    }

    /// Returns true if this function has any declared function space specifications.
    fn has_space_specifications(&self) -> bool {
        !self.space_specifications.is_empty()
    }

    /// Make a lemma which states that for the two applications of this function,
    /// the argument monotonicity properties stored in this [`FunctionMonotonicityData`] must hold.
    pub fn mk_monotonicity_lemma(&self, app1: &TypedAst, app2: &TypedAst) -> Option<Bool> {
        assert!(app1.as_dyn_ref().is_app());
        assert!(app2.as_dyn_ref().is_app());
        assert_eq!(
            app1.as_dyn_ref().decl().name(),
            app2.as_dyn_ref().decl().name()
        );
        assert_eq!(app1.as_dyn_ref().decl().name(), self.name);

        let app1_args = app1
            .typed_children()
            .expect("Correctness violation: Invalid argument types.");
        let app2_args = app2
            .typed_children()
            .expect("Correctness violation: Invalid argument types.");

        let assumptions = app1_args
            .into_iter()
            .zip(app2_args)
            .enumerate()
            .filter(|(_, (arg1, arg2))| *arg1 != *arg2)
            .map(|(i, (arg1, arg2))| {
                match self.monotone_arguments.get(&i) {
                    Some(Monotonicity::Positive) => arg1.le(&arg2), // arg1 <= arg2
                    Some(Monotonicity::Negative) => arg2.le(&arg1), // arg1 >= arg2
                    None => arg1.eq(&arg2),                         // arg1 == arg2
                }
                .unwrap_or_else(|_| unreachable!("`arg1` and `arg2` always have the same type"))
            })
            .collect::<Vec<_>>();

        if !assumptions.is_empty() {
            let comparison = app1.le(app2).unwrap_or_else(|_e| {
                unreachable!("`app1` and `app2` always have the same type.");
            });

            Some(Bool::and(&assumptions).implies(&comparison))
        } else {
            None
        }
    }

    /// Immediately generate and assert all monotonicity lemmas that are required to ensure the
    /// `new_app` function application is monotonic with respect to all of the existing function applications.
    pub fn eagerly_assert_monotonicity_lemmas(
        &mut self,
        solver: &mut impl AbstractSolver,
        new_app: &TypedAst,
    ) {
        // Assuming we are not in lazy mode, immediately add all monotonicity lemmas
        // for this function application.
        for other_app in self.occurrences.iter() {
            debug!(
                "Asserting: Monotonicity lemma for {} and {}.",
                new_app, other_app
            );
            if let Some(lemma) = self.mk_monotonicity_lemma(new_app, other_app) {
                solver.assert(&lemma);
                self.monotonicity_lemma_count += 1;
            }
            if let Some(lemma) = self.mk_monotonicity_lemma(other_app, new_app) {
                solver.assert(&lemma);
                self.monotonicity_lemma_count += 1;
            }
        }
    }

    /// Immediately generate and assert all lemmas that relate the `new_app` function application
    /// to all function space specifications for this function.
    ///
    /// We generate two lemmas for each application-specification pair: one for the "down" monotone
    /// relaxation and one for the "up" monotone relaxation.
    ///
    /// TODO: For integers, we should generate a lemma for the original specification variant as well.
    pub fn eagerly_assert_specification_lemmas(
        &mut self,
        solver: &mut impl AbstractSolver,
        new_app: &TypedAst,
    ) {
        for fn_spec in &self.space_specifications {
            debug!(
                "Asserting: Specification lemmas for {} and {fn_spec:?}.",
                new_app
            );

            // Ignore specifications that are trivially satisfied (i.e. have constant boolean output
            // covering whole [0,1] interval).
            if !fn_spec.down.has_boolean_output_0_1() {
                let lemma1 = fn_spec.down.mk_application_in_space_lemma(new_app);
                solver.assert(&lemma1);
                self.specification_lemma_count += 1;
            }
            if !fn_spec.up.has_boolean_output_0_1() {
                let lemma2 = fn_spec.up.mk_application_in_space_lemma(new_app);
                solver.assert(&lemma2);
                self.specification_lemma_count += 1;
            }
        }
    }

    /// Immediately generate and assert all consistency lemmas that relate the `new_spec`
    /// function space specification to all existing specifications for this function.
    pub fn eagerly_assert_consistency_lemmas(
        &mut self,
        solver: &mut impl AbstractSolver,
        new_spec: &MonotoneFnSpec,
        cnf_expansion_cutoff: u64,
    ) {
        // Check if the new specification has a variant with constant boolean output covering whole [0,1] interval.
        let new_up_out_0_1 = new_spec.up.has_boolean_output_0_1();
        let new_down_out_0_1 = new_spec.down.has_boolean_output_0_1();

        if new_up_out_0_1 && new_down_out_0_1 {
            return; // No need to generate consistency lemmas for trivially satisfied specifications.
        }

        for other_spec in &self.space_specifications {
            debug!("Asserting: Consistency lemmas for {new_spec:?} and {other_spec:?}.");

            // Only generate consistency lemmas for the up-down and down-up monotone relaxations.
            // The other combinations cannot conflict and are ignored.

            // Ignore pairs that can not conflict -- they either cannot have overlapping input spaces
            // or cannot have disjoint output intervals.
            if new_spec.up.can_have_overlap_inputs(&other_spec.down)
                && new_spec.up.can_have_disjoint_output(&other_spec.down)
            {
                // No need to call `handle_assert` here, as these lemmas do not contain any function applications.
                assert_consistency_lemma(
                    solver,
                    &new_spec.up,
                    &other_spec.down,
                    cnf_expansion_cutoff,
                    &mut self.consistency_lemma_count,
                    &mut self.consistency_assertion_count,
                );
            }
            if other_spec.up.can_have_overlap_inputs(&new_spec.down)
                && other_spec.up.can_have_disjoint_output(&new_spec.down)
            {
                assert_consistency_lemma(
                    solver,
                    &other_spec.up,
                    &new_spec.down,
                    cnf_expansion_cutoff,
                    &mut self.consistency_lemma_count,
                    &mut self.consistency_assertion_count,
                );
            }
            //println!("[{}; arity={}] Lemma count: {}", self.name, self.signature.0.len(), self.consistency_lemma_count);
        }
    }

    /// Build a table which holds the evaluated arguments and their output for each known
    /// function application.
    ///
    /// This is used as a lookup table to quickly check for violated lemmas (not having to
    /// compare all pairs of function applications explicitely).
    fn build_app_table(&self, model: &Model) -> EvaluatedAppTable {
        let mut table = EvaluatedAppTable::new();

        for app in self.occurrences.iter() {
            let (args, output) = model_eval_int_function(app, model);
            let output_grouped_rows = table.entry(output).or_default();
            let row_applications = output_grouped_rows.entry(args).or_default();
            row_applications.push(app.clone());
        }

        table
    }

    /// Returns true if `left` is a "greater" input vector than `right` with respect to
    /// input monotonicity. The method also returns false if the vectors are incomparable.
    ///
    /// The method uses information about argument monotonicity stored
    /// in this [`FunctionMonotonicityData`].
    pub fn is_greater_input_vector(&self, left: &[u32], right: &[u32]) -> bool {
        for i in 0..self.signature.0.len() {
            let left_arg = left[i];
            let right_arg = right[i];
            if left_arg == right_arg {
                // Left can only be lesser based on arguments that have different values.
                continue;
            }

            match self.monotone_arguments.get(&i) {
                None => {
                    // If the input vectors differ in a non-monotonic input, they are
                    // incomparable, therefore, left is not "greater".
                    return false;
                }
                Some(Monotonicity::Positive) => {
                    // The left input needs to be higher or equal for the left
                    // input vector to be considered "greater".
                    if left_arg < right_arg {
                        return false;
                    }
                }
                Some(Monotonicity::Negative) => {
                    // Reversed: Left needs to be lower or equal for the left
                    // input vector to be considered "greater".
                    if left_arg > right_arg {
                        return false;
                    }
                }
            }
        }

        true
    }

    /// Lazily generate all monotonicity, specification, and consistency lemmas violated in
    /// `model`, building fn application and specification lookup tables only once.
    pub fn lazily_assert_lemmas(
        &mut self,
        solver: &mut impl AbstractSolver,
        model: &Model,
        cnf_expansion_cutoff: u64,
        defer_consistency_lemmas: bool,
    ) -> (usize, usize, usize) {
        // Build evaluated function application lookup table if necessary.
        let app_table = (self.has_monotonicity() || self.has_space_specifications())
            .then(|| self.build_app_table(model));

        // Assert violated monotonicity lemmas
        let created_mono_lemmas = app_table
            .as_ref()
            .map(|table| self.lazily_assert_monotonicity_lemmas(solver, table))
            .unwrap_or(0);

        // Build evaluated function specification lookup table if necessary.
        let spec_table = self
            .has_space_specifications()
            .then(|| build_spec_table(&self.space_specifications, model));

        // Assert violated specification lemmas
        let created_spec_lemmas = match (app_table.as_ref(), spec_table.as_ref()) {
            (Some(app_table), Some(spec_table)) => {
                let count = lazily_assert_specification_lemmas(solver, app_table, spec_table);
                self.specification_lemma_count += count;
                count
            }
            _ => 0,
        };

        let created_consistency_lemmas = if created_spec_lemmas == 0 || !defer_consistency_lemmas {
            // Assert violated consistency lemmas
            spec_table
                .as_ref()
                .map(|table| {
                    let count = lazily_assert_consistency_lemmas(
                        solver,
                        self.space_specifications.len(),
                        table,
                        cnf_expansion_cutoff,
                        &mut self.consistency_assertion_count,
                    );
                    self.consistency_lemma_count += count;
                    count
                })
                .unwrap_or(0)
        } else {
            0
        };

        (
            created_mono_lemmas,
            created_spec_lemmas,
            created_consistency_lemmas,
        )
    }

    /// Lazily assert all monotonicity lemmas that are violated in the given `model`.
    ///
    /// That is, for each function application pair, if the applications violate monotonicity,
    /// generate and assert the lemmas necessary to prevent these breaking cases in future models.
    fn lazily_assert_monotonicity_lemmas(
        &mut self,
        solver: &mut impl AbstractSolver,
        app_table: &EvaluatedAppTable,
    ) -> usize {
        if !self.has_monotonicity() {
            return 0;
        }

        // For all inputs that generate value `H`, check all inputs that generate value
        // `L` s.t. `L < H`. Some of these input pairs could be breaking monotonicity, assuming
        // we can show that `L` is a "greater" input vector than `H`.
        let mut created_lemmas = 0;
        for (high_output, high_occurrences) in app_table.iter() {
            for (low_output, low_occurrences) in app_table.iter() {
                if low_output >= high_output {
                    // Only compare occurrences that produce `high_output` with all occurrences
                    // that produce a smaller `low_output` value.
                    continue;
                }

                for (high_row, high_applications) in high_occurrences.iter() {
                    for (low_row, low_applications) in low_occurrences.iter() {
                        // If the low input vector is greater than the high input vector,
                        // we have monotonicity violation, because input(low) >= input(high),
                        // but output(low) < output(high). We need to assert that all
                        // occurrences that resulted in these contradictory observations
                        // are handled properly.
                        if self.is_greater_input_vector(low_row, high_row) {
                            for low_app in low_applications {
                                for high_app in high_applications {
                                    let lemma =
                                        self.mk_monotonicity_lemma(high_app, low_app).expect(
                                            "Unreachable: The lemma must exist if it is violated.",
                                        );
                                    debug!(
                                        "Asserting: Lazy monotonicity lemma for {high_app:?} and {low_app:?}."
                                    );
                                    solver.assert(&lemma);
                                    self.monotonicity_lemma_count += 1;
                                    created_lemmas += 1;
                                }
                            }
                        }
                    }
                }
            }
        }

        created_lemmas
    }
}

/// Build a table which maps evaluated function specification output bounds and input bounds to the
/// corresponding function specification variants.
///
/// This is used as a lookup table to quickly check for violated lemmas (not having to
/// compare all pairs of function applications explicitely).
/// Full-range outputs [0,1] cannot be violated or conflict and are ignored.
fn build_spec_table<'a>(
    space_specifications: &'a LinkedHashSet<MonotoneFnSpec>,
    model: &Model,
) -> EvaluatedSpecTable<'a> {
    let mut table = EvaluatedSpecTable::new();

    for spec in space_specifications {
        for fn_spec in [&spec.up, &spec.down] {
            let output = model_eval_fn_spec_output(fn_spec, model);
            if output == (0, 1) {
                continue;
            }
            let input = model_eval_fn_spec_args(fn_spec, model);
            table
                .entry(output)
                .or_default()
                .entry(input)
                .or_default()
                .push(fn_spec);
        }
    }

    table
}

/// Check usages of this function in the given `model`. If the usages violate any function
/// space specification, lazily generate the specification lemmas necessary to prevent these
/// breaking cases in future models.
///
/// Currently, this method only can handle Boolean functions.
fn lazily_assert_specification_lemmas(
    solver: &mut impl AbstractSolver,
    app_table: &EvaluatedAppTable,
    spec_table: &EvaluatedSpecTable,
) -> usize {
    // Only check pairs where the application output falls outside the specification
    // bounds: specs requiring 0 vs applications producing 1, and specs requiring 1 vs
    // applications producing 0.
    let mut created_lemmas = 0;

    if let Some(zero_specs) = spec_table.get(&(0, 0))
        && let Some(one_apps) = app_table.get(&1)
    {
        created_lemmas += assert_specification_lemmas_if_violated(solver, zero_specs, one_apps);
    }

    if let Some(one_specs) = spec_table.get(&(1, 1))
        && let Some(zero_apps) = app_table.get(&0)
    {
        created_lemmas += assert_specification_lemmas_if_violated(solver, one_specs, zero_apps);
    }

    created_lemmas
}

/// Assert the consistency lemma of `a` and `b` (as the assertions of
/// `FnSpec::mk_assertion_hybrid`), and add to the counts. The lemma counter is
/// incremented by one if the lemma has any assertions, and the assertion counter
/// is incremented by the number of assertions for the lemma.
fn assert_consistency_lemma(
    solver: &mut impl AbstractSolver,
    a: &FnSpec,
    b: &FnSpec,
    cnf_expansion_cutoff: u64,
    lemma_count: &mut usize,
    assertion_count: &mut usize,
) {
    let assertions = FnSpec::mk_assertion_hybrid(a, b, cnf_expansion_cutoff);
    if !assertions.is_empty() {
        *lemma_count += 1;
    }
    for lemma in assertions {
        solver.assert(&lemma);
        *assertion_count += 1;
    }
}

/// Check all pairs of function space specifications for this function in the given `model`.
/// If a pair violates any consistency lemma, lazily generate the lemmas necessary to prevent
/// these breaking cases in future models.
///
/// Returns the number of lemmas, and adds the number of their assertions to `assertion_count`.
///
/// Currently, this method only can handle Boolean functions.
fn lazily_assert_consistency_lemmas(
    solver: &mut impl AbstractSolver,
    spec_count: usize,
    spec_table: &EvaluatedSpecTable,
    cnf_expansion_cutoff: u64,
    assertion_count: &mut usize,
) -> usize {
    if spec_count < 2 {
        return 0;
    }

    // Only compare variants with disjoint singleton outputs: (1,1) vs (0,0).
    // The specs with output [0,1] cannot conflict and are ignored.
    let mut created_lemmas = 0;
    if let (Some(zero_rows), Some(one_rows)) = (spec_table.get(&(0, 0)), spec_table.get(&(1, 1))) {
        for (one_input_row, one_specs) in one_rows {
            for (zero_input_row, zero_specs) in zero_rows {
                // Compare the input bounds of the two classes of specifications that evaluate to the same values.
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

                // For all pairs of specifications that evaluate to the same (conflicting) values, we generate a
                // consistency lemma (using their symbolic atoms).
                for one_spec in one_specs {
                    for zero_spec in zero_specs {
                        debug!(
                            "Asserting: Lazy consistency lemma for {one_spec:?} and {zero_spec:?}."
                        );
                        assert_consistency_lemma(
                            solver,
                            one_spec,
                            zero_spec,
                            cnf_expansion_cutoff,
                            &mut created_lemmas,
                            assertion_count,
                        );
                    }
                }
            }
        }
    }

    created_lemmas
}

/// Assert specification lemmas for every function application row whose evaluated args
/// fall within the input bounds of a specification, and the application output falls
/// outside the specification bounds. Returns the number of lemmas asserted.
///
/// This should be only called after some filtering of trivial non-conflicting cases.
/// See [`lazily_assert_specification_lemmas`] for more details.
fn assert_specification_lemmas_if_violated(
    solver: &mut impl AbstractSolver,
    spec_rows: &BTreeMap<Vec<(u32, u32)>, Vec<&FnSpec>>,
    app_rows: &BTreeMap<Vec<u32>, Vec<TypedAst>>,
) -> usize {
    let mut created_lemmas = 0;

    for (arg_bounds, fn_specs) in spec_rows {
        for (args, applications) in app_rows {
            if !args
                .iter()
                .zip(arg_bounds)
                .all(|(arg, (low, high))| low <= arg && arg <= high)
            {
                continue;
            }

            // For all specifications that evaluate to the same values and all applications that evaluate to
            // the same values, we generate a specification lemma (using their symbolic atoms).
            for fn_spec in fn_specs {
                for app in applications {
                    let lemma = fn_spec.mk_application_in_space_lemma(app);
                    debug!("Asserting: Lazy specification lemma for {app} and {fn_spec:?}.");
                    solver.assert(&lemma);
                    created_lemmas += 1;
                }
            }
        }
    }

    created_lemmas
}

impl<INNER: AbstractSolver> InstantiatedMonotoneSolver<INNER> {
    /// Create a new solver in eager mode.
    pub fn new(inner: INNER) -> InstantiatedMonotoneSolver<INNER> {
        InstantiatedMonotoneSolver {
            inner,
            has_asserted: BTreeSet::new(),
            lazy_lemma_creation: false,
            function_info: BTreeMap::new(),
            force_lazy_reinitialization: false,
            defer_lazy_consistency_lemmas: false,
            cnf_expansion_cutoff: get_env_u64("CNF_EXPANSION_CUTOFF", 32),
        }
    }

    /// Create a new solver in lazy mode.
    pub fn new_lazy(
        inner: INNER,
        force_reinitialization: bool,
        defer_consistency_lemmas: bool,
    ) -> InstantiatedMonotoneSolver<INNER> {
        InstantiatedMonotoneSolver {
            inner,
            has_asserted: BTreeSet::new(),
            lazy_lemma_creation: true,
            function_info: BTreeMap::new(),
            force_lazy_reinitialization: force_reinitialization,
            defer_lazy_consistency_lemmas: defer_consistency_lemmas,
            cnf_expansion_cutoff: get_env_u64("CNF_EXPANSION_CUTOFF", 32),
        }
    }

    /// Count the number of monotonicity lemmas that have been asserted across all functions.
    pub fn count_used_monotonicity_lemmas(&self) -> usize {
        self.function_info
            .values()
            .map(|v| v.monotonicity_lemma_count)
            .sum()
    }

    /// Count the number of specification lemmas that have been asserted across all functions.
    pub fn count_used_specification_lemmas(&self) -> usize {
        self.function_info
            .values()
            .map(|v| v.specification_lemma_count)
            .sum()
    }

    /// Count the number of consistency lemmas that have been asserted across all functions.
    pub fn count_used_consistency_lemmas(&self) -> usize {
        self.function_info
            .values()
            .map(|v| v.consistency_lemma_count)
            .sum()
    }

    /// Count the number of assertions of the asserted consistency lemmas. This may differ
    /// from the number of consistency lemmas generated, because some lemmas may be broken
    /// down and asserted as multiple assertions (e.g. as CNF clauses).
    pub fn count_used_consistency_assertions(&self) -> usize {
        self.function_info
            .values()
            .map(|v| v.consistency_assertion_count)
            .sum()
    }

    /// Set the monotonicity of the given function argument.
    fn set_monotonicity(
        &mut self,
        f: &FuncDecl,
        i: usize,
        monotonicity: Monotonicity,
    ) -> Result<(), anyhow::Error> {
        let name = f.name();
        if self
            .function_info
            .get(&name)
            .is_some_and(|info| info.has_space_specifications())
        {
            anyhow::bail!(
                "Monotonicity of `{name}` must be declared before all function space specifications for `{name}`."
            );
        }
        if self.has_asserted.contains(&name) {
            anyhow::bail!(
                "Monotonicity of `{name}` must be declared before all assertions using `{name}`."
            );
        }

        if i >= f.arity() {
            anyhow::bail!(
                "Argument `{i}` not valid for function with arity `{}`.",
                f.arity()
            );
        }

        self.ensure_function_info(f)?
            .monotone_arguments
            .insert(i, monotonicity);
        Ok(())
    }

    /// Set the function space specification for the given function.
    ///
    /// If the function is supposed to be monotone, it must be declared beforehand.
    /// When the function is declared monotone, the given specification is extended accordingly.
    ///
    /// TODO: This method only handles Boolean cases for now, but it can be extended to handle
    /// non-Boolean functions in the future.
    fn set_fn_space_spec(&mut self, f: &FuncDecl, fn_spec: FnSpec) -> Result<(), anyhow::Error> {
        let name = f.name();
        if self.has_asserted.contains(&name) {
            anyhow::bail!(
                "Function space specification of `{name}` must be declared before all ordinary assertions using `{name}`."
            );
        }

        // Extend the function space specification with respect to the monotonicity.
        let empty_monotonicity = BTreeMap::new();
        let arg_monotonicity = self
            .function_info
            .get(&f.name())
            .map(|info| &info.monotone_arguments)
            .unwrap_or(&empty_monotonicity);
        let monotone_fn_spec = fn_spec.extend_with_monotonicity_boolean(arg_monotonicity);

        if self
            .function_info
            .get(&name)
            .is_some_and(|info| info.space_specifications.contains(&monotone_fn_spec))
        {
            // If this function specification already exists, we can skip the rest of the logic.
            return Ok(());
        }

        // Assert the consistency lemmas for the monotone function space specifications.
        if !self.lazy_lemma_creation
            && let Some(info) = self.function_info.get_mut(&name)
        {
            info.eagerly_assert_consistency_lemmas(
                &mut self.inner,
                &monotone_fn_spec,
                self.cnf_expansion_cutoff,
            );
        }

        // Store the new monotone function space specification for later lemma creation.
        self.ensure_function_info(f)?
            .space_specifications
            .insert(monotone_fn_spec);

        Ok(())
    }

    fn ensure_function_info(
        &mut self,
        f: &FuncDecl,
    ) -> Result<&mut FunctionMonotonicityData, anyhow::Error> {
        let (domain, range) = extract_function_type_signature(f)?;

        Ok(self
            .function_info
            .entry(f.name())
            .or_insert_with_key(|name| FunctionMonotonicityData {
                name: name.clone(),
                signature: (domain, range),
                monotone_arguments: BTreeMap::new(),
                occurrences: LinkedHashSet::new(),
                monotonicity_lemma_count: 0,
                specification_lemma_count: 0,
                consistency_lemma_count: 0,
                consistency_assertion_count: 0,
                space_specifications: LinkedHashSet::new(),
            }))
    }

    /// This method:
    ///  - In eager mode: Adds all monotonicity and specification lemmas relevant to the given
    ///    function application, assuming these lemmas have not been already added before.
    ///  - Saves the function application for later model-based lemma creation.
    fn handle_function_application(&mut self, app: Dynamic) {
        assert!(app.is_app());
        let fn_name = app.decl().name();
        let has_specs = self
            .function_info
            .get(&fn_name)
            .is_some_and(|info| info.has_space_specifications());
        let has_mono = self
            .function_info
            .get(&fn_name)
            .is_some_and(|info| info.has_monotonicity());

        if !has_specs && !has_mono {
            return;
        }

        let app = TypedAst::try_from(app)
            .expect("Correctness violation: Function application has invalid type.");

        let info = self
            .function_info
            .get_mut(&fn_name)
            .expect("Function info must exist when specifications or monotonicity are declared.");

        if info.occurrences.contains(&app) {
            // If this function application has already been seen before, we can skip the rest
            return;
        }

        if !self.lazy_lemma_creation {
            if has_specs {
                info.eagerly_assert_specification_lemmas(&mut self.inner, &app);
            }
            if has_mono {
                info.eagerly_assert_monotonicity_lemmas(&mut self.inner, &app);
            }
        }

        info.occurrences.insert(app);
    }

    /// Handle an ordinary assertion by extracting all function applications and handling them.
    fn handle_assert(&mut self, formula: &Bool) {
        for app in extract_function_applications(formula) {
            self.has_asserted.insert(app.decl().name());
            self.handle_function_application(app);
        }
    }
}

impl<INNER: AbstractSolver> AbstractMonotoneSolver for InstantiatedMonotoneSolver<INNER> {
    fn set_monotone(&mut self, f: &FuncDecl, i: usize) -> Result<(), anyhow::Error> {
        self.set_monotonicity(f, i, Monotonicity::Positive)
    }

    fn set_antimonotone(&mut self, f: &FuncDecl, i: usize) -> Result<(), anyhow::Error> {
        self.set_monotonicity(f, i, Monotonicity::Negative)
    }

    fn is_monotone(&self, f: &FuncDecl, i: usize) -> Option<Monotonicity> {
        self.function_info
            .get(&f.name())
            .and_then(|info| info.monotone_arguments.get(&i).copied())
    }

    fn set_fn_space_specification(
        &mut self,
        f: &FuncDecl,
        args_low: &[TypedAst],
        args_high: &[TypedAst],
        out_low: &TypedAst,
        out_high: &TypedAst,
    ) -> Result<(), anyhow::Error> {
        let fn_spec = FnSpec::from_bounds(args_low, args_high, out_low, out_high);

        // If the specification has constant boolean output covering whole [0,1] interval (i.e.,
        // `low=0` and `high=1`), then it is trivially satisfied (and cannot conflict with any other
        // specifications), so we can skip it.
        if fn_spec.has_boolean_output()
            && out_low.as_value() == Some(0)
            && out_high.as_value() == Some(1)
        {
            return Ok(());
        }

        self.set_fn_space_spec(f, fn_spec)
    }

    fn get_fn_specifications(&self, f: &FuncDecl) -> LinkedHashSet<MonotoneFnSpec> {
        self.function_info
            .get(&f.name())
            .map(|info| info.space_specifications.clone())
            .unwrap_or_default()
    }
}

impl<INNER: AbstractSolver> AbstractSolver for InstantiatedMonotoneSolver<INNER> {
    fn assert(&mut self, formula: &Bool) {
        self.inner.assert(formula);
        self.handle_assert(formula);
    }

    fn check(&mut self) -> SatResult {
        loop {
            // We need a loop because in lazy mode, the first result may not be final.
            info!(
                "Starting the search with {} monotonicity lemmas, {} specification lemmas, and {} consistency lemmas (broken down as {} assertions).",
                self.count_used_monotonicity_lemmas(),
                self.count_used_specification_lemmas(),
                self.count_used_consistency_lemmas(),
                self.count_used_consistency_assertions()
            );

            let start = Instant::now();
            let result = self.inner.check();
            let elapsed = start.elapsed();
            info!("Solving took {elapsed:?}");
            if !self.lazy_lemma_creation || result != SatResult::Sat {
                // If the result is not SAT, the result is always final.
                // If the lazy lemma creation is turned off, the result is also always final.
                info!(
                    "Found exact solution using {} monotonicity lemmas, {} specification lemmas, and {} consistency lemmas (broken down as {} assertions).",
                    self.count_used_monotonicity_lemmas(),
                    self.count_used_specification_lemmas(),
                    self.count_used_consistency_lemmas(),
                    self.count_used_consistency_assertions()
                );
                return result;
            } else {
                info!("Found a potential solution. Generating lazy lemmas...");
            }

            // If the lazy lemma creation is turned on, we have to check that the resulting
            // model does not violate monotonicity or function space specifications, and if it
            // does, add new lemmas to prevent it.

            let generation_start = Instant::now();
            let model = self
                .inner
                .get_model()
                .expect("Unreachable: Result is SAT but model does not exist.");

            let mut created_mono_lemmas = 0usize;
            let mut created_spec_lemmas = 0usize;
            let mut created_consistency_lemmas = 0usize;
            let consistency_assertions_before = self.count_used_consistency_assertions();
            for fun_data in self.function_info.values_mut() {
                let (mono, spec, consistency) = fun_data.lazily_assert_lemmas(
                    &mut self.inner,
                    &model,
                    self.cnf_expansion_cutoff,
                    self.defer_lazy_consistency_lemmas,
                );
                created_mono_lemmas += mono;
                created_spec_lemmas += spec;
                created_consistency_lemmas += consistency;
            }
            info!(
                "Generating lazy lemmas took {:?}.",
                generation_start.elapsed()
            );

            let created_lemmas =
                created_mono_lemmas + created_spec_lemmas + created_consistency_lemmas;
            if created_lemmas == 0 {
                // All lazy lemmas are satisfied. We can actually report the SAT result.
                info!(
                    "Lazy lemma creation converged with {} monotonicity lemmas, {} specification lemmas, and {} consistency lemmas (broken down as {} assertions).",
                    self.count_used_monotonicity_lemmas(),
                    self.count_used_specification_lemmas(),
                    self.count_used_consistency_lemmas(),
                    self.count_used_consistency_assertions()
                );
                return result;
            } else {
                info!(
                    "Generated {created_mono_lemmas} additional monotonicity lemmas, {created_spec_lemmas} additional specification lemmas, and {created_consistency_lemmas} additional consistency lemmas (broken down as {} assertions). Total lemmas: {} monotonicity, {} specification, {} consistency (broken down as {} assertions).",
                    self.count_used_consistency_assertions() - consistency_assertions_before,
                    self.count_used_monotonicity_lemmas(),
                    self.count_used_specification_lemmas(),
                    self.count_used_consistency_lemmas(),
                    self.count_used_consistency_assertions()
                );

                if self.force_lazy_reinitialization {
                    self.reinitialize();
                }
            }
        }
    }

    fn get_model(&self) -> Option<Model> {
        self.inner.get_model()
    }

    fn get_assertions(&self) -> Vec<Bool> {
        self.inner.get_assertions()
    }

    fn reinitialize(&mut self) {
        self.inner.reinitialize();
    }

    fn assign_atom_bias(&mut self, biases: &[(Bool, bool)]) {
        self.inner.assign_atom_bias(biases);
    }

    fn to_smt2(&mut self) -> Result<String, anyhow::Error> {
        if self.lazy_lemma_creation {
            anyhow::bail!("{LAZY_EXPORT_ERROR}");
        }
        // In eager mode, all lemmas are asserted into the inner solver as soon as the
        // corresponding specification or function application is known, so the query of
        // the inner solver is complete.
        self.inner.to_smt2()
    }
}

impl<INNER: AbstractOptimizeSolver> AbstractOptimizeSolver for InstantiatedMonotoneSolver<INNER> {
    fn assert_soft_with_class(
        &mut self,
        formula: &Bool,
        weight: BigRational,
        class: Option<Symbol>,
    ) {
        self.inner.assert_soft_with_class(formula, weight, class);
        self.handle_assert(formula);
    }

    fn get_lower(&self, objective_id: u32) -> Option<Dynamic> {
        self.inner.get_lower(objective_id)
    }

    fn get_upper(&self, objective_id: u32) -> Option<Dynamic> {
        self.inner.get_upper(objective_id)
    }

    fn register_model_handler(&self, callback: Box<dyn Fn(&Model)>) {
        self.inner.register_model_handler(callback)
    }
}

impl<INNER: AbstractBoundedIntSolver> AbstractBoundedIntSolver
    for InstantiatedMonotoneSolver<INNER>
{
    fn declare_int(
        &mut self,
        f: &FuncDecl,
        domain: Option<(u32, u32)>,
    ) -> Result<(), anyhow::Error> {
        self.inner.declare_int(f, domain)
    }
}

fn get_env_u64(key: &str, default: u64) -> u64 {
    std::env::var(key)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}
