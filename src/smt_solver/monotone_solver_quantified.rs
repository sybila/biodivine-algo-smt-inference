use crate::smt_solver::typed_ast::{AstType, MapDynAst, TypedAst};
use crate::smt_solver::{
    AbstractBoundedIntSolver, AbstractMonotoneSolver, AbstractOptimizeSolver, AbstractSolver,
    FnSpec, MonotoneFnSpec, Monotonicity, extract_function_applications,
    extract_function_type_signature,
};
use linked_hash_set::LinkedHashSet;
use num_rational::BigRational;
use std::collections::{BTreeMap, BTreeSet};
use z3::ast::{Ast, Bool, Dynamic, forall_const};
use z3::{FuncDecl, Model, SatResult, Symbol};

pub struct QuantifiedMonotoneSolver<INNER: AbstractSolver> {
    inner: INNER,
    /// When quantification over Boolean input is detected, one quantified variable is eliminated
    /// by explicitly instantiating the two possible values.
    optimize_boolean_quantifiers: bool,
    /// When not `None`, the solver will emit a single quantified assertion for each function
    /// instead of emitting a separate assertion for individual monotonicity constraints.
    /// The solver uses this set to identify functions that already have their monotonicity
    /// asserted and thus do not need new assertions.
    merged_monotonicity_constraints: Option<BTreeSet<String>>,
    /// Known update-function declarations. The bool is `true` once "registration phase" is closed,
    /// i.e. the function has appeared in an ordinary assertion (and therefore no new monotonicity or
    /// space specification constraints can be added for it anymore).
    /// We are saving the whole declaration, not just the name, because we have to take the declaration from
    /// somewhere before creating the merged constraint.
    known_functions: BTreeMap<String, (FuncDecl, bool)>,
    function_info: BTreeMap<String, BTreeMap<usize, Monotonicity>>,
    /// Function space specifications for each update function (each specification is a tuple of input space
    /// bounds and function output bounds).
    ///
    /// TODO: We may not need to store this here at all (and just assert the constraints as we go), but it may
    /// be useful later if we decide to do some "merged assertion" of multiple space specifications at once.
    fn_space_specifications: BTreeMap<String, LinkedHashSet<FnSpec>>,
}

impl<INNER: AbstractSolver> QuantifiedMonotoneSolver<INNER> {
    pub fn new(inner: INNER, optimize_boolean_quantifiers: bool) -> Self {
        // Gets rid of the "WARNING: optimization with quantified constraints is not supported"
        z3::set_global_param("warning", "false");
        Self {
            inner,
            optimize_boolean_quantifiers,
            merged_monotonicity_constraints: None,
            known_functions: BTreeMap::new(),
            function_info: BTreeMap::new(),
            fn_space_specifications: BTreeMap::new(),
        }
    }

    pub fn new_merge(inner: INNER, optimize_boolean_quantifiers: bool) -> Self {
        // Gets rid of the "WARNING: optimization with quantified constraints is not supported"
        z3::set_global_param("warning", "false");
        Self {
            inner,
            optimize_boolean_quantifiers,
            merged_monotonicity_constraints: Some(BTreeSet::new()),
            known_functions: BTreeMap::new(),
            function_info: BTreeMap::new(),
            fn_space_specifications: BTreeMap::new(),
        }
    }

    pub fn should_merge_monotonicity_constraints(&self) -> bool {
        self.merged_monotonicity_constraints.is_some()
    }

    pub fn as_inner(&self) -> &INNER {
        &self.inner
    }

    pub fn into_inner(self) -> INNER {
        self.inner
    }

    /// Create a quantified monotonicity constraint for a single specific argument of
    /// an uninterpreted function (as opposed to creating one constraint that aggregates
    /// all monotonicity info).
    fn mk_single_monotonicity_constraint(
        &self,
        f: &FuncDecl,
        i: usize,
        is_positive: bool,
    ) -> Result<Bool, anyhow::Error> {
        let (domain, range) = extract_function_type_signature(f)?;

        if i >= domain.len() {
            anyhow::bail!(
                "Argument `{i}` not valid for function with arity `{}`.",
                f.arity()
            );
        }

        // Quantified variables representing function arguments:
        let mut args: Vec<TypedAst> = domain
            .iter()
            .enumerate()
            .map(|(i, it)| it.new_const(format!("arg_{}", i)))
            .collect();

        if domain[i] == AstType::Bool && self.optimize_boolean_quantifiers {
            // If the argument is a Bool, we can build a slightly more optimized encoding:
            // Positive: `forall args: f(args[i=0]) <= f(args[i=1])`
            // Negative: `forall args: f(args[i=0]) >= f(args[i=1])`

            args[i] = TypedAst::Bool(Bool::from_bool(false));
            let f_args_0 = TypedAst::cast_dynamic(range, f.apply(&args.iter().dyn_vec()));
            args[i] = TypedAst::Bool(Bool::from_bool(true));
            let f_args_1 = TypedAst::cast_dynamic(range, f.apply(&args.iter().dyn_vec()));

            let f_args_0_le_f_args_1 = if is_positive {
                f_args_0.le(&f_args_1)?
            } else {
                f_args_1.le(&f_args_0)?
            };

            args.remove(i); // The constant value does not need to be quantified.
            return Ok(forall_const(
                &args.iter().dyn_vec(),
                &[],
                &f_args_0_le_f_args_1,
            ));
        }

        // Otherwise, for `Int` values we are building this generic formula:
        // Positive: `forall args,y: (args[i] <= y) -> (f(args) <= f(args[i=y]))`
        // Negative: `forall args,y: (args[i] <= y) -> (f(args) >= f(args[i=y]))`

        let y = domain[i].new_const("y");

        // A copy of `args` that will be used for quantification:
        let mut quantified_vars = Vec::new();
        quantified_vars.push(y.clone());
        quantified_vars.extend(args.clone());

        // args[i] <= y
        let args_i_le_y = args[i].le(&y)?;

        let f_args = TypedAst::cast_dynamic(range, f.apply(&args.iter().dyn_vec()));
        args[i] = y;
        let f_args_y = TypedAst::cast_dynamic(range, f.apply(&args.iter().dyn_vec()));

        // f(args) <= f(args[i=y]) (or swapped if not positive)
        let f_args_le_f_args_y = if is_positive {
            f_args.le(&f_args_y)?
        } else {
            f_args_y.le(&f_args)?
        };

        Ok(forall_const(
            &quantified_vars.iter().dyn_vec(),
            &[],
            &args_i_le_y.implies(&f_args_le_f_args_y),
        ))
    }

    fn mk_unified_monotonicity_constraint(
        &self,
        f: &FuncDecl,
        monotonicity: &BTreeMap<usize, Monotonicity>,
    ) -> Result<Bool, anyhow::Error> {
        let (domain, range) = extract_function_type_signature(f)?;

        // Two sets of quantified variables representing function arguments:
        let args: Vec<(TypedAst, TypedAst)> = domain
            .iter()
            .enumerate()
            .map(|(i, it)| {
                (
                    it.new_const(format!("arg_x_{}", i)),
                    it.new_const(format!("arg_y_{}", i)),
                )
            })
            .collect();

        // Require that x <= y (for positively monotone), x >= y (for negatively monotone),
        // and x == y (for unrestricted).
        let assumptions = args
            .iter()
            .enumerate()
            .map(|(i, (x, y))| match monotonicity.get(&i) {
                None => x.eq(y),
                Some(Monotonicity::Positive) => x.le(y),
                Some(Monotonicity::Negative) => y.le(x),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let assumption = Bool::and(&assumptions);

        let x_args = args.iter().map(|(x, _)| x.as_dyn_ref()).collect::<Vec<_>>();
        let f_x = TypedAst::cast_dynamic(range, f.apply(&x_args));

        let y_args = args.iter().map(|(_, y)| y.as_dyn_ref()).collect::<Vec<_>>();
        let f_y = TypedAst::cast_dynamic(range, f.apply(&y_args));

        let mut quantified_vars = Vec::new();
        quantified_vars.extend(x_args);
        quantified_vars.extend(y_args);

        Ok(forall_const(
            &quantified_vars,
            &[],
            &assumption.implies(&f_x.le(&f_y)?),
        ))
    }

    /// Check if the function has appeared in an ordinary assertion (and therefore no new monotonicity
    /// or space specification constraints can be added for it anymore).
    fn is_ordinarily_asserted(&self, name: &str) -> bool {
        self.known_functions
            .get(name)
            .is_some_and(|(_, is_asserted)| *is_asserted)
    }

    /// Record a function in `known_functions` (with a value of `is_ordinarily_asserted`).
    ///
    /// `is_ordinarily_asserted` distinguishes between "ordinary" assertions and "registration-phase"
    /// constraints (space specification or monotonicity).
    fn note_function(&mut self, decl: FuncDecl, is_ordinarily_asserted: bool) {
        let name = decl.name();
        match self.known_functions.get_mut(&name) {
            Some((_, closed)) => {
                if is_ordinarily_asserted {
                    *closed = true;
                }
            }
            None => {
                self.known_functions
                    .insert(name, (decl, is_ordinarily_asserted));
            }
        }
    }

    /// Assert a registration-phase constraint (space specification or monotonicity) and record
    /// the function (but do not mark it as ordinarily asserted yet).
    fn assert_registration(
        &mut self,
        formula: &Bool,
        function: &FuncDecl,
    ) -> Result<(), anyhow::Error> {
        self.inner.assert(formula);

        if self.known_functions.contains_key(&function.name()) {
            return Ok(());
        }

        // `FuncDecl` is not `Clone`; obtain an owned declaration via a dummy application.
        let (domain, _) = extract_function_type_signature(function)?;
        let args: Vec<TypedAst> = domain
            .iter()
            .enumerate()
            .map(|(i, ty)| ty.new_const(format!("_registered_fn_{}", i)))
            .collect();
        self.note_function(function.apply(&args.iter().dyn_vec()).decl(), false);
        Ok(())
    }

    fn set_monotonicity(
        &mut self,
        f: &FuncDecl,
        i: usize,
        monotonicity: Monotonicity,
    ) -> Result<(), anyhow::Error> {
        let name = f.name();
        if self.is_ordinarily_asserted(name.as_str()) {
            anyhow::bail!(
                "Monotonicity of `{name}` must be declared before all assertions using `{name}`."
            );
        }

        // In merge mode, the merged constraint of a function is asserted only once (at the
        // first `check` or `to_smt2`), so monotonicity declared afterwards would be lost.
        if self
            .merged_monotonicity_constraints
            .as_ref()
            .is_some_and(|merged| merged.contains(&name))
        {
            anyhow::bail!(
                "Monotonicity of `{name}` must be declared before the first check or SMT-LIB export (its merged monotonicity constraint is already asserted)."
            );
        }

        if i >= f.arity() {
            anyhow::bail!(
                "Argument `{i}` not valid for function with arity `{}`.",
                f.arity()
            );
        }

        self.function_info
            .entry(f.name())
            .or_default()
            .insert(i, monotonicity);

        if !self.should_merge_monotonicity_constraints() {
            // If constraint merging is turned off, immediately assert the monotonicity
            // for this specific function input.
            let is_positive = monotonicity == Monotonicity::Positive;
            self.assert_registration(
                &self.mk_single_monotonicity_constraint(f, i, is_positive)?,
                f,
            )?;
        }

        Ok(())
    }

    /// Create a quantified specification constraint for an uninterpreted update function.
    /// The constraint ensures that if the input arguments are within the given space bounds, then the
    /// output value of the function is within the given output value bounds.
    ///
    /// The constraint has the following form:
    /// ```text
    /// forall arg_vector: ((\bigwedge_{i=0}^{n} argument_low[i] <= arg_vector[i] <= argument_high[i]) ->
    ///                     (output_low <= f(arg_vector) <= output_high))
    /// ```
    fn mk_function_space_constraint(
        f: &FuncDecl,
        argument_low: &[TypedAst],
        argument_high: &[TypedAst],
        output_low: &TypedAst,
        output_high: &TypedAst,
    ) -> Result<Bool, anyhow::Error> {
        let (domain, range) = extract_function_type_signature(f)?;

        if argument_low.len() != domain.len() || argument_high.len() != domain.len() {
            anyhow::bail!("Function input space argument bounds have invalid length.");
        }

        // Variables representing the arguments of the update function (used for quantification)
        let args: Vec<TypedAst> = domain
            .iter()
            .enumerate()
            .map(|(i, ty)| ty.new_const(format!("fn_input_arg_{}_{}", f.name(), i)))
            .collect();

        let input_in_bounds = args
            .iter()
            .enumerate()
            .map(|(i, arg)| {
                Ok(Bool::and(&[
                    argument_low[i].le(arg)?,
                    arg.le(&argument_high[i])?,
                ]))
            })
            .collect::<Result<Vec<_>, anyhow::Error>>()?;

        let f_output = TypedAst::cast_dynamic(range, f.apply(&args.iter().dyn_vec()));
        let output_in_bounds = Bool::and(&[output_low.le(&f_output)?, f_output.le(output_high)?]);

        Ok(forall_const(
            &args.iter().dyn_vec(),
            &[],
            &Bool::and(&input_in_bounds).implies(&output_in_bounds),
        ))
    }

    /// Create unified monotonicity assertions for functions that have some declared monotonicity
    /// but do not have a corresponding assertion yet.
    fn add_merged_monotonicity_assertions(&mut self) {
        let Some(already_asserted) = self.merged_monotonicity_constraints.as_ref() else {
            // If constraint merging is turned off, the method silently returns.
            return;
        };

        // Functions that don't appear in any ordinary or registration-phase constraints are ignored.

        let mut handled = Vec::new();

        for (fn_name, (declaration, _)) in &self.known_functions {
            if already_asserted.contains(fn_name) {
                // This function was already handled in previous checks.
                continue;
            }

            // After this iteration, the function will be considered as asserted and will not be
            // considered again.
            handled.push(fn_name.clone());

            let Some(monotonicity) = self.function_info.get(fn_name) else {
                // If the function has no monotonicity constraints, skip it and never test it again.
                continue;
            };

            self.inner.assert(
                &self
                    .mk_unified_monotonicity_constraint(declaration, monotonicity)
                    .expect("Correctness violation: Cannot create monotonicity constraint."),
            );
        }

        // Save all handled functions to prevent repeated asserts.
        if let Some(asserted) = self.merged_monotonicity_constraints.as_mut() {
            asserted.extend(handled);
        }
    }
}

impl<INNER: AbstractSolver> AbstractMonotoneSolver for QuantifiedMonotoneSolver<INNER> {
    fn set_monotone(&mut self, f: &FuncDecl, i: usize) -> Result<(), anyhow::Error> {
        self.set_monotonicity(f, i, Monotonicity::Positive)
    }

    fn set_antimonotone(&mut self, f: &FuncDecl, i: usize) -> Result<(), anyhow::Error> {
        self.set_monotonicity(f, i, Monotonicity::Negative)
    }

    fn is_monotone(&self, f: &FuncDecl, i: usize) -> Option<Monotonicity> {
        self.function_info
            .get(&f.name())
            .and_then(|info| info.get(&i).copied())
    }

    fn set_fn_space_specification(
        &mut self,
        f: &FuncDecl,
        args_low: &[TypedAst],
        args_high: &[TypedAst],
        out_low: &TypedAst,
        out_high: &TypedAst,
    ) -> Result<(), anyhow::Error> {
        let name = f.name();
        if self.is_ordinarily_asserted(&name) {
            anyhow::bail!(
                "Function space specification of `{name}` must be declared before all ordinary assertions using `{name}`."
            );
        }

        if args_low.len() != f.arity() || args_high.len() != f.arity() {
            anyhow::bail!(
                "Expected {} function input space argument bounds for `{name}`, but got {} and {}.",
                f.arity(),
                args_low.len(),
                args_high.len()
            );
        }

        // If the specification has constant boolean output covering whole [0,1] interval (i.e.,
        // `low=0` and `high=1`), then it is trivially satisfied and we can skip it.
        if out_high.ast_type() == AstType::Bool
            && out_low.as_value() == Some(0)
            && out_high.as_value() == Some(1)
        {
            return Ok(());
        }

        self.assert_registration(
            &Self::mk_function_space_constraint(f, args_low, args_high, out_low, out_high)?,
            f,
        )?;

        let fn_spec = FnSpec::from_bounds(args_low, args_high, out_low, out_high);
        self.fn_space_specifications
            .entry(name)
            .or_default()
            .insert(fn_spec);
        Ok(())
    }

    fn get_fn_specifications(&self, f: &FuncDecl) -> LinkedHashSet<MonotoneFnSpec> {
        let Some(specs) = self.fn_space_specifications.get(&f.name()) else {
            return LinkedHashSet::default();
        };
        let default_monotonicity = BTreeMap::new();
        let function_info = self
            .function_info
            .get(&f.name())
            .unwrap_or(&default_monotonicity);
        specs
            .iter()
            .map(|spec| MonotoneFnSpec::new_boolean(spec, function_info))
            .collect()
    }
}

impl Default for QuantifiedMonotoneSolver<z3::Solver> {
    fn default() -> Self {
        QuantifiedMonotoneSolver {
            inner: z3::Solver::new(),
            optimize_boolean_quantifiers: true,
            merged_monotonicity_constraints: None,
            function_info: BTreeMap::new(),
            known_functions: BTreeMap::new(),
            fn_space_specifications: BTreeMap::new(),
        }
    }
}

impl<INNER: AbstractSolver> AbstractSolver for QuantifiedMonotoneSolver<INNER> {
    fn assert(&mut self, formula: &Bool) {
        self.inner.assert(formula);

        // Remember functions that already appeared in an (ordinary) assertion:
        for app in extract_function_applications(formula) {
            self.note_function(app.decl(), true);
        }
    }

    fn check(&mut self) -> SatResult {
        self.add_merged_monotonicity_assertions();
        self.inner.check()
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
        // Merged monotonicity constraints are otherwise only asserted in `check`. This is
        // idempotent, so a later `check` does not assert them again; afterwards, `set_monotone`
        // fails for every function handled here.
        self.add_merged_monotonicity_assertions();
        self.inner.to_smt2()
    }
}

impl<INNER: AbstractOptimizeSolver> AbstractOptimizeSolver for QuantifiedMonotoneSolver<INNER> {
    fn assert_soft_with_class(
        &mut self,
        formula: &Bool,
        weight: BigRational,
        class: Option<Symbol>,
    ) {
        self.inner.assert_soft_with_class(formula, weight, class);

        // Remember functions that already appeared in an assertion:
        for app in extract_function_applications(formula) {
            self.note_function(app.decl(), true);
        }
    }

    fn get_lower(&self, objective_id: u32) -> Option<Dynamic> {
        self.inner.get_lower(objective_id)
    }

    fn get_upper(&self, objective_id: u32) -> Option<Dynamic> {
        self.inner.get_upper(objective_id)
    }

    fn register_model_handler(&self, callback: Box<dyn Fn(&Model)>) {
        self.inner.register_model_handler(callback);
    }
}

impl<INNER: AbstractBoundedIntSolver> AbstractBoundedIntSolver for QuantifiedMonotoneSolver<INNER> {
    fn declare_int(
        &mut self,
        f: &FuncDecl,
        domain: Option<(u32, u32)>,
    ) -> Result<(), anyhow::Error> {
        self.inner.declare_int(f, domain)
    }
}

#[cfg(test)]
mod tests {
    use crate::smt_solver::typed_ast::TypedAst;
    use crate::smt_solver::{AbstractMonotoneSolver, AbstractSolver, QuantifiedMonotoneSolver};
    use z3::ast::Bool;
    use z3::{FuncDecl, Sort};

    /// In merge mode, a function known from a specification gets its merged monotonicity
    /// constraint at the first export, so monotonicity declared later must be rejected.
    #[test]
    fn merged_monotonicity_after_export_is_rejected() {
        let f = FuncDecl::new("f", &[&Sort::bool()], &Sort::bool());
        let mut solver = QuantifiedMonotoneSolver::new_merge(z3::Solver::new(), true);
        let low = TypedAst::from(Bool::from_bool(false));
        let high = TypedAst::from(Bool::from_bool(true));
        solver
            .set_fn_space_specification(
                &f,
                std::slice::from_ref(&low),
                std::slice::from_ref(&low),
                &high,
                &high,
            )
            .unwrap();
        solver.to_smt2().unwrap();
        assert!(solver.set_monotone(&f, 0).is_err());
    }
}
