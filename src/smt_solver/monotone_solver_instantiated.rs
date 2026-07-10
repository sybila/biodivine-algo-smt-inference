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
use z3::ast::{Ast, Bool, Dynamic};
use z3::{FuncDecl, Model, SatResult, Symbol};

type FunctionName = String;
// Maps evaluated output values to the corresponding evaluated input vectors and
// function applications that produce that input-output combination.
type EvaluatedAppTable = BTreeMap<u32, BTreeMap<Vec<u32>, Vec<TypedAst>>>;

pub struct InstantiatedMonotoneSolver<INNER: AbstractSolver> {
    inner: INNER,
    /// Indicates that the solver should add monotonicity and specification lemmas lazily during solving.
    lazy_lemma_creation: bool,
    /// Indicate that when doing lazy lemma creation, the solver should re-initialize itself
    /// after each iteration to clean up the stale solver state.
    ///
    /// Note that in most instances, this should not be necessary and should not improve
    /// performance, but there can be edge cases where reinitialization does help.
    force_lazy_reinitialization: bool,
    /// Indicates which functions appeared in existing assertions (monotonicity must be declared
    /// before the function is first used).
    has_asserted: BTreeSet<FunctionName>,
    /// Stores internal info about function applications, monotonicity, and function space specifications
    /// related to each function. This includes all lemmas that have been asserted for a given function.
    /// An entry is created when monotonicity and/or function space specifications are declared.
    function_info: BTreeMap<FunctionName, FunctionMonotonicityData>,
}

/// Stores internal info about function applications and lemmas related to one of the
/// uninterpreted functions.
///
/// An entry is created when monotonicity and/or function space specifications are declared.
/// `arguments` is only non-empty for functions with at least one declared monotone argument.
#[derive(Clone)]
struct FunctionMonotonicityData {
    name: FunctionName,
    // Type signature of the function.
    signature: (Vec<AstType>, AstType),
    // Stores function arguments that are declared as monotone.
    monotone_arguments: BTreeMap<usize, Monotonicity>,
    // Stores all unique usages of every function (should all be the same type).
    occurrences: LinkedHashSet<TypedAst>,
    // Remembers all monotonicity lemmas already asserted for a given function.
    monotonicity_lemmas: Vec<Bool>,
    // Remembers all specification lemmas already asserted for a given function.
    specification_lemmas: Vec<Bool>,
    // Remembers all consistency lemmas already asserted for a given function.
    consistency_lemmas: Vec<Bool>,
    /// Function space specifications for this function, including precomputed variants for
    /// monotone relaxations.
    space_specifications: LinkedHashSet<MonotoneFnSpec>,
}

impl FunctionMonotonicityData {
    fn has_monotonicity(&self) -> bool {
        !self.monotone_arguments.is_empty()
    }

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

    /// Immediately generate and assert all lemmas that are required to ensure the `new_app`
    /// function application is monotonic in terms of the existing function applications.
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
                self.monotonicity_lemmas.push(lemma);
            }
            if let Some(lemma) = self.mk_monotonicity_lemma(other_app, new_app) {
                solver.assert(&lemma);
                self.monotonicity_lemmas.push(lemma);
            }
        }
    }

    /// Build a table which holds the evaluated arguments and their output for each known
    /// function application.
    ///
    /// This is used to quickly check for violated lemmas.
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

    /// Lazily generate all monotonicity, specification, and consistency lemmas violated in
    /// `model`, building the application lookup table only once.
    pub fn lazily_assert_lemmas(
        &mut self,
        solver: &mut impl AbstractSolver,
        model: &Model,
    ) -> (usize, usize, usize) {
        // First, build a table which holds the evaluated arguments and their output for each
        // known function application.
        let app_table = (self.has_monotonicity() || self.has_space_specifications())
            .then(|| self.build_app_table(model));

        let created_mono_lemmas = app_table
            .as_ref()
            .map(|table| self.lazily_assert_monotonicity_lemmas(solver, table))
            .unwrap_or(0);

        let created_spec_lemmas = app_table
            .as_ref()
            .map(|table| self.lazily_assert_specification_lemmas(solver, model, table))
            .unwrap_or(0);

        let created_consistency_lemmas = self.lazily_assert_consistency_lemmas(solver, model);

        (
            created_mono_lemmas,
            created_spec_lemmas,
            created_consistency_lemmas,
        )
    }

    /// Check usages of this function in the given `model`. If the usages are not monotonic,
    /// lazily generate the monotonicity lemmas necessary to prevent these breaking cases
    /// in future models.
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
                                    solver.assert(&lemma);
                                    self.monotonicity_lemmas.push(lemma);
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

    /// Immediately generate and assert all lemmas that relate the `new_app` function application
    /// to all function space specifications for this function.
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
            let (lemma1, lemma2) = fn_spec.mk_application_in_space_lemmas(new_app);
            solver.assert(&lemma1);
            solver.assert(&lemma2);
            self.specification_lemmas.push(lemma1);
            self.specification_lemmas.push(lemma2);
        }
    }

    /// Check usages of this function in the given `model`. If the usages violate any function
    /// space specification, lazily generate the specification lemmas necessary to prevent these
    /// breaking cases in future models.
    ///
    /// Currently, this method only can handle Boolean functions.
    fn lazily_assert_specification_lemmas(
        &mut self,
        solver: &mut impl AbstractSolver,
        model: &Model,
        app_table: &EvaluatedAppTable,
    ) -> usize {
        if !self.has_space_specifications() {
            return 0;
        }

        // Build a table which maps evaluated output bounds to the corresponding specification
        // variants. Full-range outputs [0,1] cannot be violated and are ignored.
        let mut spec_table: BTreeMap<(u32, u32), Vec<&FnSpec>> = BTreeMap::new();

        for spec in &self.space_specifications {
            for fn_spec in [&spec.up, &spec.down] {
                let output = model_eval_fn_spec_output(fn_spec, model);
                if output == (0, 1) {
                    continue;
                }
                spec_table.entry(output).or_default().push(fn_spec);
            }
        }

        // Only check pairs where the application output falls outside the specification
        // bounds: specs requiring 0 vs applications producing 1, and specs requiring 1 vs
        // applications producing 0.
        let mut created_lemmas = 0;

        if let Some(zero_specs) = spec_table.get(&(0, 0))
            && let Some(one_apps) = app_table.get(&1)
        {
            created_lemmas += lazily_assert_application_in_space_lemmas_if_violated(
                solver,
                &mut self.specification_lemmas,
                zero_specs,
                one_apps,
                model,
            );
        }

        if let Some(one_specs) = spec_table.get(&(1, 1))
            && let Some(zero_apps) = app_table.get(&0)
        {
            created_lemmas += lazily_assert_application_in_space_lemmas_if_violated(
                solver,
                &mut self.specification_lemmas,
                one_specs,
                zero_apps,
                model,
            );
        }

        created_lemmas
    }

    /// Immediately generate and assert all consistency lemmas that relate the `new_spec`
    /// function space specification to all existing specifications for this function.
    pub fn eagerly_assert_consistency_lemmas(
        &mut self,
        solver: &mut impl AbstractSolver,
        new_spec: &MonotoneFnSpec,
    ) {
        for other_spec in &self.space_specifications {
            if new_spec.have_same_constant_output(other_spec) {
                continue;
            }
            debug!("Asserting: Consistency lemmas for {new_spec:?} and {other_spec:?}.");
            let lemma1 = new_spec.up.mk_non_conflicting_lemma(&other_spec.down);
            let lemma2 = other_spec.up.mk_non_conflicting_lemma(&new_spec.down);
            // No need to call `handle_assert` here, as these lemmas do not contain any function applications.
            solver.assert(&lemma1);
            solver.assert(&lemma2);
            self.consistency_lemmas.push(lemma1);
            self.consistency_lemmas.push(lemma2);
        }
    }

    /// Check all pairs of function space specifications for this function in the given `model`.
    /// If a pair violates any consistency lemma, lazily generate the lemmas necessary to prevent
    /// these breaking cases in future models.
    ///
    /// Currently, this method only can handle Boolean functions.
    fn lazily_assert_consistency_lemmas(
        &mut self,
        solver: &mut impl AbstractSolver,
        model: &Model,
    ) -> usize {
        if self.space_specifications.len() < 2 {
            return 0;
        }

        // Build a table which maps evaluated output bounds to the corresponding specification
        // variants. Full-range outputs [0,1] cannot conflict and are ignored.
        let mut spec_table: BTreeMap<(u32, u32), Vec<&FnSpec>> = BTreeMap::new();

        for spec in &self.space_specifications {
            for fn_spec in [&spec.up, &spec.down] {
                let output = model_eval_fn_spec_output(fn_spec, model);
                if output == (0, 1) {
                    continue;
                }
                spec_table.entry(output).or_default().push(fn_spec);
            }
        }

        // Only compare variants with disjoint singleton outputs: (1,1) vs (0,0).
        let mut created_lemmas = 0;
        if let (Some(zero_specs), Some(one_specs)) =
            (spec_table.get(&(0, 0)), spec_table.get(&(1, 1)))
        {
            for one_spec in one_specs {
                for zero_spec in zero_specs {
                    created_lemmas += lazily_assert_non_conflicting_lemma_if_violated(
                        solver,
                        &mut self.consistency_lemmas,
                        one_spec,
                        zero_spec,
                        model,
                    );
                }
            }
        }

        created_lemmas
    }
}

/// Assert application-in-space lemmas for every function application row whose evaluated
/// arguments fall within the input bounds of a specification with a conflicting output bound.
/// Returns the number of lemmas asserted.
fn lazily_assert_application_in_space_lemmas_if_violated(
    solver: &mut impl AbstractSolver,
    specification_lemmas: &mut Vec<Bool>,
    fn_specs: &[&FnSpec],
    app_rows: &BTreeMap<Vec<u32>, Vec<TypedAst>>,
    model: &Model,
) -> usize {
    let mut created_lemmas = 0;

    for fn_spec in fn_specs {
        let arg_bounds = model_eval_fn_spec_args(fn_spec, model);
        for (args, applications) in app_rows {
            if !args
                .iter()
                .zip(&arg_bounds)
                .all(|(arg, (low, high))| low <= arg && arg <= high)
            {
                continue;
            }

            for app in applications {
                let lemma = fn_spec.mk_application_in_space_lemma(app);
                debug!("Asserting: Lazy specification lemma for {app} and {fn_spec:?}.");
                solver.assert(&lemma);
                specification_lemmas.push(lemma);
                created_lemmas += 1;
            }
        }
    }

    created_lemmas
}

/// Assert a single non-conflicting lemma between two [`FnSpec`] variants if it is violated in
/// `model`. Returns `1` if a lemma was asserted, `0` otherwise.
fn lazily_assert_non_conflicting_lemma_if_violated(
    solver: &mut impl AbstractSolver,
    consistency_lemmas: &mut Vec<Bool>,
    left: &FnSpec,
    right: &FnSpec,
    model: &Model,
) -> usize {
    let left_output_bounds = model_eval_fn_spec_output(left, model);
    let right_output_bounds = model_eval_fn_spec_output(right, model);

    // Full-range output on either side makes the consequent trivially true.
    if left_output_bounds == (0, 1) || right_output_bounds == (0, 1) {
        return 0;
    }
    // If outputs already intersect, the lemma cannot be violated.
    if boolean_value_bounds_intersect_in_model(left_output_bounds, right_output_bounds) {
        return 0;
    }
    // If outputs are disjoint, the lemma can only be violated if the arguments intersect.
    if !left.argument_bounds_intersect_in_model(right, model) {
        return 0;
    }

    let lemma = left.mk_non_conflicting_lemma(right);
    debug!("Asserting: Lazy consistency lemma for {left:?} and {right:?}.");
    solver.assert(&lemma);
    consistency_lemmas.push(lemma);
    1
}

impl<INNER: AbstractSolver> InstantiatedMonotoneSolver<INNER> {
    pub fn new(inner: INNER) -> InstantiatedMonotoneSolver<INNER> {
        InstantiatedMonotoneSolver {
            inner,
            has_asserted: BTreeSet::new(),
            lazy_lemma_creation: false,
            function_info: BTreeMap::new(),
            force_lazy_reinitialization: false,
        }
    }

    pub fn new_lazy(
        inner: INNER,
        force_reinitialization: bool,
    ) -> InstantiatedMonotoneSolver<INNER> {
        InstantiatedMonotoneSolver {
            inner,
            has_asserted: BTreeSet::new(),
            lazy_lemma_creation: true,
            function_info: BTreeMap::new(),
            force_lazy_reinitialization: force_reinitialization,
        }
    }

    pub fn count_used_monotonicity_lemmas(&self) -> usize {
        let mut total = 0;
        for v in self.function_info.values() {
            total += v.monotonicity_lemmas.len();
        }
        total
    }

    pub fn count_used_specification_lemmas(&self) -> usize {
        let mut total = 0;
        for v in self.function_info.values() {
            total += v.specification_lemmas.len();
        }
        total
    }

    pub fn count_used_consistency_lemmas(&self) -> usize {
        let mut total = 0;
        for v in self.function_info.values() {
            total += v.consistency_lemmas.len();
        }
        total
    }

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
    /// If it is declared monotone, the specification is extended accordingly.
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
            // If this function space specification already exists, we can skip the rest of the logic.
            // TODO: Return even earlier..
            return Ok(());
        }

        // Assert the consistency lemmas for the monotone function space specifications.
        if !self.lazy_lemma_creation
            && let Some(info) = self.function_info.get_mut(&name)
        {
            info.eagerly_assert_consistency_lemmas(&mut self.inner, &monotone_fn_spec);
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
                monotonicity_lemmas: Vec::new(),
                specification_lemmas: Vec::new(),
                consistency_lemmas: Vec::new(),
                space_specifications: LinkedHashSet::new(),
            }))
    }

    /// This method:
    ///  - In eager mode: Adds all monotonicity and specification lemmas relevant to the given
    ///    function application, assuming these lemmas have not been already added before.
    ///  - Saves the function application for later lemma creation.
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
        // `low=0` and `high=1`), then it is trivially satisfied and we can skip it.
        if fn_spec.has_boolean_output()
            && out_low.as_value() == Some(0)
            && out_high.as_value() == Some(1)
        {
            return Ok(());
        }

        // TODO: Add some more complex checks for other trivial cases.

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

            let result = self.inner.check();
            if !self.lazy_lemma_creation || result != SatResult::Sat {
                // If the result is not SAT, the result is always final.
                // If the lazy lemma creation is turned off, the result is also always final.
                info!(
                    "Found exact solution using {} monotonicity lemmas, {} specification lemmas, and {} consistency lemmas.",
                    self.count_used_monotonicity_lemmas(),
                    self.count_used_specification_lemmas(),
                    self.count_used_consistency_lemmas()
                );
                return result;
            } else {
                info!("Found a potential solution. Generating lazy lemmas...");
            }

            // If the lazy lemma creation is turned on, we have to check that the resulting
            // model does not violate monotonicity or function space specifications, and if it
            // does, add new lemmas to prevent it.

            let model = self
                .inner
                .get_model()
                .expect("Unreachable: Result is SAT but model does not exist.");

            let mut created_mono_lemmas = 0usize;
            let mut created_spec_lemmas = 0usize;
            let mut created_consistency_lemmas = 0usize;
            for fun_data in self.function_info.values_mut() {
                let (mono, spec, consistency) =
                    fun_data.lazily_assert_lemmas(&mut self.inner, &model);
                created_mono_lemmas += mono;
                created_spec_lemmas += spec;
                created_consistency_lemmas += consistency;
            }

            let created_lemmas =
                created_mono_lemmas + created_spec_lemmas + created_consistency_lemmas;
            if created_lemmas == 0 {
                // All lazy lemmas are satisfied. We can actually report the SAT result.
                info!(
                    "Lazy lemma creation converged with {} monotonicity lemmas, {} specification lemmas, and {} consistency lemmas.",
                    self.count_used_monotonicity_lemmas(),
                    self.count_used_specification_lemmas(),
                    self.count_used_consistency_lemmas()
                );
                return result;
            } else {
                info!(
                    "Generated {created_mono_lemmas} additional monotonicity lemmas, {created_spec_lemmas} additional specification lemmas, and {created_consistency_lemmas} additional consistency lemmas. Total lemmas: {} monotonicity, {} specification, {} consistency.",
                    self.count_used_monotonicity_lemmas(),
                    self.count_used_specification_lemmas(),
                    self.count_used_consistency_lemmas()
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
