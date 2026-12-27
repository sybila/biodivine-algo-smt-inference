use super::{
    Encoder, PerturbationEncoder, PerturbationSymbol, ProblemEncoder, SidecarChecks,
    UpdateFunctionSpec,
};
use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::constraints::{
    AllFixedPoints, RegulatorIsEssential, RegulatorIsMonotone, SpaceIsTrapSpace,
    UpdateFunctionOnSpace, space_bounds,
};
use crate::bn_inference::{
    BlockingAtom, EnumerationOptions, InferenceProblem, PerturbationMode, PerturbationValue,
    PerturbedElement,
};
use crate::smt_solver::DynSolverExtension;
use crate::smt_solver::extensions::all_fixed_points_cegar::AllFixedPointsCegarExtension;
use crate::smt_solver::extensions::bounded_int::BoundedIntExtension;
use crate::smt_solver::extensions::monotonicity::{
    MonotonicityEncoding, build_monotonicity_extension,
};
use crate::smt_solver::extensions::trap_spaces::build_trap_space_extension;
use crate::smt_solver::utils::{MapDynAst, Monotonicity, TypedAst, non_monotone_arity};
use crate::smt_solver::{
    FnSpec, FunctionData, FunctionDataRegistry, SoftConstraintStrategy, Solver,
};

use anyhow::bail;
use biodivine_lib_param_bn::VariableId;
use log::info;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use z3::ast::{Bool, Int};
use z3::{AstKind, SortKind};

impl Encoder for ProblemEncoder {
    fn problem(&self) -> &InferenceProblem {
        &self.problem
    }

    fn state_atom(&self, state: &str, variable: VariableId) -> &TypedAst {
        let atoms = self
            .state_atoms
            .get(state)
            .unwrap_or_else(|| panic!("Unknown state `{state}`."));
        atoms
            .get(&variable)
            .unwrap_or_else(|| panic!("Unknown variable `{variable:?}`."))
    }

    fn update_function(&self, variable: VariableId) -> &UpdateFunctionDefinition {
        self.update_functions
            .get(&variable)
            .unwrap_or_else(|| panic!("Variable `{variable:?}` not found."))
    }

    /// An application of the wild-type uninterpreted update function to `args`, or, for a fully
    /// specified one, its update expression with the regulators replaced by `args`.
    fn mk_update_function_call(&self, variable: VariableId, args: &[TypedAst]) -> TypedAst {
        let function = self.update_function(variable);

        // Check that the type is correct.
        let variable = &self.problem[variable];
        assert_eq!(
            variable.regulators.len(),
            args.len(),
            "Expected {} arguments, but got {}.",
            variable.regulators.len(),
            args.len()
        );
        for (arg, var) in args.iter().zip(variable.regulators.iter()) {
            assert_eq!(
                arg.sort_kind(),
                self.problem[*var].sort_kind(),
                "Expected variable {var:?} to have type `{:?}`.",
                arg.sort_kind()
            );
        }

        // Make the function call and wrap it into `TypedAst`.
        match function {
            UpdateFunctionDefinition::Uninterpreted(declaration) => TypedAst::cast_dynamic(
                variable.ast_type(),
                declaration.apply(&args.iter().dyn_vec()),
            ),
            UpdateFunctionDefinition::FullySpecified(expression) => {
                let substitutions = Iterator::zip(variable.regulators.iter(), args.iter())
                    .map(|(var, ast)| {
                        let ast: Bool = match ast {
                            // For `Int` variables, require them to be non-zero:
                            TypedAst::Int(value) => value.ge(Int::from_u64(1)),
                            // For `Bool` variables, just use them directly:
                            TypedAst::Bool(value) => value.clone(),
                        };
                        (*var, ast)
                    })
                    .collect::<HashMap<_, _>>();
                TypedAst::from_fn_update(expression, &substitutions)
            }
        }
    }

    fn update_function_monotone_arguments(
        &self,
        variable: VariableId,
    ) -> Option<&BTreeMap<usize, Monotonicity>> {
        match self.update_function(variable) {
            UpdateFunctionDefinition::Uninterpreted(declaration) => self
                .function_data
                .get(&declaration.name())
                .map(FunctionData::monotone_arguments),
            UpdateFunctionDefinition::FullySpecified(_) => {
                self.fully_specified_monotone_arguments.get(&variable)
            }
        }
    }

    /// The wild-type encoding of `spec`:
    /// - An uninterpreted update function keeps `spec` as it is;
    /// - A fully specified one has no symbol to attach `spec` to, so it becomes the formula
    ///   `forall x: x in box -> f_v(x) in out`, with the update expression inlined
    ///   ([`Encoder::mk_update_function_call`]). That formula has no function symbols: only the
    ///   bound atoms of `spec` can remain free.
    fn encode_update_function_spec(
        &self,
        variable: VariableId,
        spec: FnSpec,
    ) -> UpdateFunctionSpec {
        match self.update_function(variable) {
            UpdateFunctionDefinition::Uninterpreted(_) => UpdateFunctionSpec {
                specification: Some(spec),
                formula: None,
            },
            // TODO: Under the instantiated encodings, this formula is asserted next to
            //       the instantiation lemmas of the monotonicity and trap-space extensions (which
            //       only see applications of uninterpreted functions). We should formally prove
            //       that this combination is correct (this should hold because the formula has no
            //       function symbols, but the shared atoms may require some reasoning).
            //
            // The specification is expanded into a quantifier-free formula over the finitely many
            // Boolean inputs. Keeping it quantified would leave free symbolic bounds (e.g. the
            // candidate space of maximal trap space enumeration) under a quantifier, where Z3
            // returns `UNKNOWN` with `(incomplete quantifiers)`.
            UpdateFunctionDefinition::FullySpecified(_) => {
                let output = |inputs: &[Bool]| {
                    let inputs = inputs
                        .iter()
                        .cloned()
                        .map(TypedAst::Bool)
                        .collect::<Vec<_>>();
                    self.mk_update_function_call(variable, &inputs)
                        .as_bool()
                        .expect("Precondition violation: Specifications are Boolean only.")
                        .clone()
                };
                // The expansion has at most `2^(non-monotone arity)` extreme-point checks.
                // Monotone arguments are checked at their extreme points; if there are too
                // many non-monotone arguments, fall back to the quantified form.
                let monotone_arguments = self.update_function_monotone_arguments(variable);
                let empty = BTreeMap::new();
                let monotone_arguments = monotone_arguments.unwrap_or(&empty);
                let non_monotone_arity = non_monotone_arity(spec.arity(), monotone_arguments);
                let formula = if non_monotone_arity <= self.max_spec_expansion_arity {
                    if monotone_arguments.is_empty() {
                        spec.mk_expanded_with(output)
                    } else {
                        spec.mk_expanded_monotone_with(output, monotone_arguments)
                    }
                } else {
                    spec.mk_quantified_with(output)
                };
                UpdateFunctionSpec {
                    specification: None,
                    formula: Some(formula),
                }
            }
        }
    }
}

impl ProblemEncoder {
    /// Create function declarations and state atoms, register the specifications of update
    /// functions, then internally configure the bounded-int, monotonicity, trap-space, and
    /// `all_fixed_points` CEGAR extensions. Does not construct a [`Solver`].
    ///
    /// If `propagate_observations` is set to `true`, the encoder will try to inline known
    /// values of atoms that are fully determined by observations and bindings of variables in
    /// spaces (see `propagate_observations`).
    ///
    /// The monotonicity extension is built from `monotonicity` via [`build_monotonicity_extension`].
    /// `optimize_boolean_quantifiers` is forwarded there and is only used by
    /// [`MonotonicityEncoding::QuantifiedIndividual`].
    ///
    /// Fully specified monotonicity and essentiality constraints queue a `SidecarQuery`
    /// for [`Self::check_sidecars`].
    ///
    /// `max_spec_expansion_arity` is the largest number of non-monotone arguments of a fully
    /// specified update function whose subspace specification is expanded into a
    /// quantifier-free formula (see
    /// [`crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY`]); functions with more
    /// non-monotone arguments keep a quantified specification.
    ///
    /// Each inferred perturbation value gets its own atom here. Fails if a perturbation
    /// names an unknown variable or a fixed value outside the variable's domain.
    pub fn prepare(
        problem: InferenceProblem,
        propagate_observations: bool,
        monotonicity: MonotonicityEncoding,
        optimize_boolean_quantifiers: bool,
        max_spec_expansion_arity: usize,
    ) -> Result<Self, anyhow::Error> {
        problem.validate_perturbations()?;
        problem.validate_spaces()?;
        let mut encoder = ProblemEncoder {
            update_functions: problem
                .variables()
                .map(|var| {
                    let def = UpdateFunctionDefinition::from_variable_data(&problem, var);
                    (var, def)
                })
                .collect(),
            // Placeholder that is replaced by the complete registry after the constraint loop below.
            function_data: Rc::default(),
            state_atoms: problem
                .states()
                .map(|state| {
                    let atoms = Self::mk_state_atoms(&problem, state.as_str());
                    (state, atoms)
                })
                .collect(),
            perturbation_symbols: Self::mk_perturbation_symbols(&problem),
            problem,
            extensions: None,
            sidecars: SidecarChecks::Pending(Vec::new()),
            max_spec_expansion_arity,
            fully_specified_monotone_arguments: BTreeMap::new(),
        };

        if propagate_observations {
            encoder.propagate_observations();
        }

        // Declare the uninterpreted update functions with their domains. Their monotone
        // arguments are registered in the constraint loop below.
        let mut function_data = FunctionDataRegistry::default();
        for variable in encoder.problem.variables() {
            // `FuncDecl` is not `Clone`, but the declaration of an update function is
            // deterministic, so we can rebuild an equivalent one.
            let UpdateFunctionDefinition::Uninterpreted(declaration) =
                UpdateFunctionDefinition::from_variable_data(&encoder.problem, variable)
            else {
                continue;
            };

            function_data.declare(FunctionData::new(
                declaration,
                encoder.problem.regulator_domains(variable),
                encoder.problem[variable].domain,
            )?)?;
        }

        // Propagate the domains of `Int` update functions into the bounded-int extension.
        let mut bounded_int_ext = BoundedIntExtension::new_strict();
        for function in function_data.functions() {
            if function.symbol().range() == SortKind::Int {
                bounded_int_ext.declare_int(function.symbol(), Some(function.output_domain()))?;
            }
        }

        // Declare domains for known `Int` atoms:
        for atoms in encoder.state_atoms.values() {
            for (var, atom) in atoms {
                let var_data = &encoder.problem[*var];
                if var_data.is_int() {
                    if atom.as_dyn_ref().kind() == AstKind::Numeral {
                        // If observation propagation is enabled, some of these atoms could
                        // be constants, in which case we don't want to assert their bounds.
                        continue;
                    }

                    let func = atom.as_dyn_ref().decl();
                    bounded_int_ext.declare_int(&func, Some(var_data.domain))?;
                }
            }
        }

        // Declare domains for inferred `Int` perturbation atoms:
        for pert_symbols in encoder.perturbation_symbols.values() {
            for (element, pert_symbol) in pert_symbols {
                let var_data = &encoder.problem[element.value_variable()];
                if var_data.is_int()
                    && let Some(atom) = &pert_symbol.atom
                {
                    let func = atom.as_dyn_ref().decl();
                    bounded_int_ext.declare_int(&func, Some(var_data.domain))?;
                }
            }
        }

        // Configure sidecar queries for fully specified monotonicity/essentiality constraints,
        // and build the templates of `all_fixed_points` properties (through the encoder of their
        // perturbation, one per perturbation).
        // TODO: New constraint types that need pre-registration must be added here.

        // Record the declared monotonicity of fully specified update functions for expansion of
        // specifications and `¬TrapSpace(X)`. For fully specified functions the sidecar queries
        // queued below verify it before the solver is built. Uninterpreted functions keep their
        // monotonicity in `function_data` only.
        let mut fully_specified_monotone_arguments: BTreeMap<
            VariableId,
            BTreeMap<usize, Monotonicity>,
        > = BTreeMap::new();
        for (constraint, _) in encoder.problem.constraints() {
            if let Some(c) = constraint.downcast_ref::<RegulatorIsMonotone>()
                && encoder
                    .problem
                    .get_variable(c.target())
                    .is_some_and(|variable| variable.update_expression().is_some())
                && let Some(argument_index) = c.argument_index(&encoder.problem)
            {
                fully_specified_monotone_arguments
                    .entry(c.target())
                    .or_default()
                    .insert(argument_index, c.monotonicity());
            }
        }
        encoder.fully_specified_monotone_arguments = fully_specified_monotone_arguments;

        let mut sidecars = Vec::new();
        let mut all_fixed_points = Vec::new();
        let mut perturbation_encoders = BTreeMap::new();
        for (constraint, perturbation) in encoder.problem.constraints() {
            constraint.validate(&encoder.problem)?;

            // TODO: New constraint types that need pre-registration must be added here.
            if let Some(c) = constraint.downcast_ref::<RegulatorIsMonotone>() {
                let is_fully_specified = encoder
                    .update_function(c.target())
                    .as_fully_specified()
                    .is_some();
                if is_fully_specified {
                    // The sidecar verifies that the fully specified expression is monotone.
                    sidecars.push(c.sidecar_query(&encoder)?);
                } else {
                    // Monotonicity of uninterpreted functions has to be registered
                    // (only `RegulatorIsMonotone` needs this).
                    c.register_monotonicity(&encoder, &mut function_data)?;
                }
            }
            if let Some(c) = constraint.downcast_ref::<RegulatorIsEssential>() {
                if encoder
                    .update_function(c.target())
                    .as_fully_specified()
                    .is_some()
                {
                    sidecars.push(c.sidecar_query(&encoder)?);
                } else {
                    // Auxiliary ints (introduced by essentiality encoding) have to be declared.
                    // TODO: At the moment, `RegulatorIsEssential` is the only constraint whose encoding can generate
                    //       additional Int declarations. If more constraints need introducing new constants/variables,
                    //       we should consider adding an option to the encoder to allow for encoder-owned auxiliary atoms.
                    c.declare_auxiliary_ints(&encoder, &mut bounded_int_ext)?;
                }
            }
            if let Some(c) = constraint.downcast_ref::<AllFixedPoints>() {
                // The templates go to the CEGAR extension, built after this loop.
                let property = match perturbation {
                    Some(name) => {
                        let perturbation_encoder = perturbation_encoders
                            .entry(name.as_str())
                            .or_insert_with(|| encoder.perturbation_encoder(name));
                        c.mk_property(&*perturbation_encoder, Some(name))?
                    }
                    None => c.mk_property(&encoder, None)?,
                };
                all_fixed_points.push(property);
            }
        }

        // Subspace specifications of trap spaces and of direct cube-based specs (through the
        // encoder of their perturbation). Their variants need to already have monotonicity
        // information, which the loop above registers, so they need to come in a second pass.
        for (constraint, perturbation) in encoder.problem.constraints() {
            let trap_space = constraint.downcast_ref::<SpaceIsTrapSpace>();
            let function_on_space = constraint.downcast_ref::<UpdateFunctionOnSpace>();
            if trap_space.is_none() && function_on_space.is_none() {
                continue;
            }
            let constraint_encoder: &dyn Encoder = match perturbation {
                Some(name) => &*perturbation_encoders
                    .entry(name.as_str())
                    .or_insert_with(|| encoder.perturbation_encoder(name)),
                None => &encoder,
            };
            let context = match perturbation {
                Some(name) => format!(" under perturbation `{name}`"),
                None => String::new(),
            };

            if let Some(c) = trap_space {
                info!(
                    "Configuring: space `{}` is a trap space{context}.",
                    c.space()
                );
                c.register_specifications(&encoder, constraint_encoder, &mut function_data)?;
            }

            if let Some(c) = function_on_space {
                info!(
                    "Configuring: the update of `{}` is {} on space `{}`{context}.",
                    encoder.problem[c.variable()].name,
                    u8::from(c.output()),
                    c.space()
                );
                c.register_specification(&encoder, constraint_encoder, &mut function_data)?;
            }
        }

        // The registry is now complete; from now on it becomes shared and read-only.
        let function_data = Rc::new(function_data);
        encoder.function_data = Rc::clone(&function_data);

        // Now we can share the registry with the monotonicity extension.
        let monotonicity_ext = build_monotonicity_extension(
            monotonicity,
            Rc::clone(&function_data),
            optimize_boolean_quantifiers,
        );

        // The trap-space extension, only if some function has a specification.
        // By default, this is added after the monotonicity extension.
        let trap_spaces_ext = function_data
            .functions()
            .any(|it| it.has_specifications())
            .then(|| build_trap_space_extension(monotonicity, Rc::clone(&function_data)));

        // Last: All CEGAR extensions that require model decoding must come after lazy (post-check)
        // extensions, such as lazy monotonicity, and after the trap-space extension (see
        // `AllFixedPointsCegarExtension`).
        let cegar = (!all_fixed_points.is_empty())
            .then(|| AllFixedPointsCegarExtension::new(function_data, all_fixed_points));

        let mut extensions: Vec<DynSolverExtension> =
            vec![Box::new(bounded_int_ext), monotonicity_ext];
        extensions.extend(trap_spaces_ext.map(|it| it as DynSolverExtension));
        extensions.extend(cegar.map(|it| Box::new(it) as DynSolverExtension));

        encoder.extensions = Some(extensions);
        encoder.sidecars = SidecarChecks::Pending(sidecars);
        Ok(encoder)
    }

    /// Reject `%soft` with a soft [`AllFixedPoints`] property. This property is solved with CEGAR,
    /// adding soft lemmas for each counterexample found, so `%soft` would enumerate sets of
    /// counterexamples, not of actual properties. Plus the enumerated sets of assertions would
    /// grow with each iteration of the CEGAR solver.
    fn reject_soft_projection_all_fixed_points(
        &self,
        enumeration_options: Option<&EnumerationOptions>,
    ) -> Result<(), anyhow::Error> {
        let projects_soft = enumeration_options.is_some_and(|options| {
            options
                .projection
                .contains(&BlockingAtom::MaximalSoftConstraints)
        });
        if !projects_soft {
            return Ok(());
        }
        if let Some(property) = self
            .problem
            .constraints()
            .filter_map(|(c, _)| c.downcast_ref::<AllFixedPoints>())
            .find(|it| it.soft().is_some())
        {
            bail!(
                "`%soft` is not supported with soft `all_fixed_points`: {}.",
                property.name()
            );
        }
        Ok(())
    }

    /// Run queued sidecar queries as independent Z3 queries. Must be called before constructing
    /// the main [`Solver`].
    ///
    /// Returns `Ok(true)` when every query holds, `Ok(false)` when a query does not hold
    /// (the inference problem is UNSAT), and `Err` when Z3 returns UNKNOWN. An UNKNOWN
    /// result leaves the checks pending so they can be retried. Calling this again after
    /// a definitive result returns that result without running Z3 again.
    ///
    /// The first failure stops the remaining queries. Does not construct or modify a [`Solver`].
    /// [`Self::into_solver`] accepts only a successful check.
    pub fn check_sidecars(&mut self) -> Result<bool, anyhow::Error> {
        // The empty `Pending` only occupies `self.sidecars` while these queries run.
        let mut queries =
            match std::mem::replace(&mut self.sidecars, SidecarChecks::Pending(Vec::new())) {
                SidecarChecks::Passed => {
                    self.sidecars = SidecarChecks::Passed;
                    return Ok(true);
                }
                SidecarChecks::Failed => {
                    self.sidecars = SidecarChecks::Failed;
                    return Ok(false);
                }
                SidecarChecks::Pending(queries) => queries,
            };

        let mut index = 0;
        while index < queries.len() {
            match queries[index].check() {
                Ok(true) => index += 1,
                Ok(false) => {
                    self.sidecars = SidecarChecks::Failed;
                    return Ok(false);
                }
                Err(err) => {
                    self.sidecars = SidecarChecks::Pending(queries.split_off(index));
                    return Err(err);
                }
            }
        }
        self.sidecars = SidecarChecks::Passed;
        Ok(true)
    }

    /// Construct a [`Solver`] and assert remaining constraints.
    ///
    /// Must be called after [`Self::prepare`] and a successful [`Self::check_sidecars`].
    /// Consumes the extensions stored by [`Self::prepare`] and can be called only once.
    /// Sidecar checks are independent of this method.
    ///
    /// Under [`SoftConstraintStrategy::FORBIDDEN`], encoding fails if the problem contains any
    /// soft constraint (see `InferenceConstraint::soft_priority_class`). The check runs before
    /// [`Solver::new`], so a forbidden soft problem does not produce a half-built solver.
    ///
    /// If `enumeration` options are given, a projection enumeration extension is attached to the
    /// solver (before any constraint is asserted), so that every [`Solver::check`] blocks
    /// the returned solution (see also [`Solver::check_enumerate`]).
    ///
    /// # Errors
    ///
    /// Returns an error if [`Self::check_sidecars`] has not been run, if a sidecar check
    /// failed, if `strategy` is [`SoftConstraintStrategy::FORBIDDEN`] and the problem contains
    /// a soft constraint, if `strategy` is [`SoftConstraintStrategy::IGNORED`] and the problem
    /// has an [`AllFixedPoints`] property and a soft constraint, if the enumeration options are
    /// not valid (e.g.,
    /// `%soft` or `optimal_only` without [`SoftConstraintStrategy::ENFORCED`], or `%soft` with a
    /// soft [`AllFixedPoints`] property), if [`Self::into_solver`] was already called, or if
    /// [`Solver::new`] / asserting a constraint fails.
    pub fn into_solver(
        &mut self,
        strategy: SoftConstraintStrategy,
        enumeration_options: Option<&EnumerationOptions>,
    ) -> Result<Solver, anyhow::Error> {
        match &self.sidecars {
            SidecarChecks::Pending(_) => {
                bail!(
                    "ProblemEncoder::into_solver requires check_sidecars before building a solver"
                );
            }
            SidecarChecks::Failed => {
                bail!("ProblemEncoder::into_solver requires sidecar checks to succeed");
            }
            SidecarChecks::Passed => {}
        }
        if strategy == SoftConstraintStrategy::FORBIDDEN
            && self
                .problem
                .constraints()
                .any(|(c, _)| c.soft_priority_class().is_some())
        {
            bail!(
                "SoftConstraintStrategy::FORBIDDEN rejects problems that contain soft constraints"
            );
        }
        // Under `IGNORED`, the CLI decoder reads only the enforced assertions, while CEGAR checks
        // the network decoded from all of them, so with soft assertions (ordinary soft constraints
        // or soft properties) a reported network could violate a property.
        if strategy == SoftConstraintStrategy::IGNORED
            && self
                .problem
                .constraints()
                .any(|(c, _)| c.downcast_ref::<AllFixedPoints>().is_some())
            && self
                .problem
                .constraints()
                .any(|(c, _)| c.soft_priority_class().is_some())
        {
            bail!(
                "`all_fixed_points` properties together with soft constraints are not supported under the `ignored` soft constraint strategy (the decoding process for CEGAR does not support ignoring soft constraints)."
            );
        }
        self.reject_soft_projection_all_fixed_points(enumeration_options)?;
        let enumeration = enumeration_options
            .map(|options| self.mk_projection_enumeration(options))
            .transpose()?;
        let Some(extensions) = self.extensions.take() else {
            bail!("ProblemEncoder::into_solver can only be called once after prepare");
        };
        let mut solver = Solver::new(strategy, extensions)?;
        // The enumeration extension must be attached before the constraints are asserted.
        if let Some(enumeration) = enumeration {
            solver.attach_enumeration(Box::new(enumeration))?;
        }
        self.assert_into(&mut solver)?;
        Ok(solver)
    }

    /// Assert that every declared space is non-empty, then assert every constraint into an already
    /// constructed [`Solver`].
    ///
    /// A constraint with a perturbation name is asserted through the [`PerturbationEncoder`]
    /// for that name, built once per perturbation. Other constraints use this wild-type encoder.
    pub(crate) fn assert_into(&self, solver: &mut Solver) -> Result<(), anyhow::Error> {
        self.assert_spaces_not_empty(solver)?;

        let encoders = self
            .problem
            .perturbations()
            .map(|name| {
                let encoder = self.perturbation_encoder(&name);
                (name, encoder)
            })
            .collect::<BTreeMap<_, _>>();
        for (constraint, perturbation) in self.problem.constraints() {
            let encoder: &dyn Encoder = match perturbation {
                Some(name) => encoders
                    .get(name)
                    .expect("Correctness violation: Unknown perturbation."),
                None => self,
            };
            constraint.assert_self(encoder, solver)?;
        }
        Ok(())
    }

    /// Add `spec` of the update function of `variable` to `function_data`, if:
    /// - the function is uninterpreted, and
    /// - `spec` stays a specification under `encoder` ([`Encoder::encode_update_function_spec`]),
    ///   i.e., it is not turned entirely into a formula.
    ///
    /// The formula part, if any, is not added here: the constraint asserts it itself.
    ///
    /// Arguments:
    /// - `self` (the wild type) gives the declaration.
    /// - `encoder` is the constraint's: `self`, or its perturbation encoder.
    ///
    /// Used by [`Self::prepare`], after all monotone arguments are registered.
    pub(crate) fn register_specification(
        &self,
        encoder: &dyn Encoder,
        variable: VariableId,
        spec: FnSpec,
        function_data: &mut FunctionDataRegistry,
    ) -> Result<(), anyhow::Error> {
        let Some(declaration) = self.update_function(variable).as_uninterpreted() else {
            return Ok(());
        };
        if let Some(spec) = encoder
            .encode_update_function_spec(variable, spec)
            .specification
        {
            function_data
                .get_mut(&declaration.name())
                .expect("Correctness violation: Uninterpreted function must be declared.")
                .add_specification(spec)?;
        }
        Ok(())
    }

    /// Assert `low <= high` for every variable of every space: spaces cannot be empty (to
    /// allow for optional spaces, we can use a selector variable).
    ///
    /// **Boolean only**, like spaces.
    fn assert_spaces_not_empty(&self, solver: &mut Solver) -> Result<(), anyhow::Error> {
        for name in self.problem.spaces() {
            let conjuncts = self
                .problem
                .variables()
                .map(|variable| {
                    let (low, high) = space_bounds(self, &name, variable);
                    low.implies(high)
                })
                .collect::<Vec<_>>();

            info!("Asserting: space `{name}` is not empty.");
            solver.assert(&Bool::and(&conjuncts))?;
        }
        Ok(())
    }

    /// Encoder that applies the named perturbation on top of the wild-type encoding.
    ///
    /// # Panics
    ///
    /// The perturbation must exist in this [`ProblemEncoder`].
    pub fn perturbation_encoder(&self, perturbation: &str) -> PerturbationEncoder<'_> {
        let entries = self
            .problem
            .get_perturbation(perturbation)
            .unwrap_or_else(|| panic!("Unknown perturbation `{perturbation}`."));
        let symbols = self
            .perturbation_symbols
            .get(perturbation)
            .unwrap_or_else(|| panic!("Unknown perturbation `{perturbation}`."));
        let mut regulations: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for (element, entry) in entries {
            if let PerturbedElement::Regulation { regulator, target } = *element {
                let index = self.problem[target]
                    .regulator_index(regulator)
                    .expect("Correctness violation: Perturbed regulation does not exist.");
                regulations
                    .entry(target)
                    .or_default()
                    .push((index, *element, entry));
            }
        }
        PerturbationEncoder {
            wild_type: self,
            entries,
            symbols,
            regulations,
        }
    }

    /// Symbol of the inferred value of `element` in `perturbation`.
    ///
    /// A free SMT constant of the type of [`PerturbedElement::value_variable`]. Returns `None`
    /// for fixed values, unlisted elements, and unknown perturbations.
    pub fn perturbation_value_atom(
        &self,
        perturbation: &str,
        element: PerturbedElement,
    ) -> Option<&TypedAst> {
        self.perturbation_symbols
            .get(perturbation)?
            .get(&element)?
            .atom
            .as_ref()
    }

    /// Boolean constant that is true when the candidate `element` is perturbed in `perturbation`.
    /// Only relevant for candidate perturbations.
    ///
    /// Returns `None` for elements that must be perturbed, unlisted elements, and unknown
    /// perturbations.
    pub fn perturbation_selector_symbol(
        &self,
        perturbation: &str,
        element: PerturbedElement,
    ) -> Option<&Bool> {
        self.perturbation_symbols
            .get(perturbation)?
            .get(&element)?
            .selector
            .as_ref()
    }

    /// A formula that is true exactly in models where `element` of `perturbation` decodes to
    /// `decoded` (see [`Self::decode_perturbed_element`]).
    ///
    /// For a candidate, `None` (unperturbed) gives `!selector`, and `Some(v)` gives
    /// `selector & atom = v` (just `selector` for a fixed value). For an element that must be
    /// perturbed, it is `atom = v` for an inferred value and `true` for a fixed one.
    pub fn mk_perturbation_eq(
        &self,
        perturbation: &str,
        element: PerturbedElement,
        decoded: Option<u32>,
    ) -> Bool {
        let selector = self.perturbation_selector_symbol(perturbation, element);
        let Some(value) = decoded else {
            return selector
                .expect("Correctness violation: Only a candidate can be unperturbed.")
                .not();
        };
        let mut conjuncts = Vec::from_iter(selector.cloned());
        if let Some(atom) = self.perturbation_value_atom(perturbation, element) {
            conjuncts.push(
                atom.eq(&atom.ast_type().new_value(value))
                    .expect("Correctness violation: Atom and its value are incomparable."),
            );
        }
        Bool::and(&conjuncts)
    }

    /// Creates the SMT constants of each perturbation: one atom per inferred value, and one
    /// Boolean selector per candidate. Every declared perturbation gets an entry, which is empty
    /// when all its elements must be fixed to numeric constants (no symbol needed).
    ///
    /// Variable atoms and selectors use `perturbation_{name}_value_{v}` and
    /// `perturbation_{name}_selector_{v}`. Regulation ones use
    /// `perturbation_{name}_regulation_value_{r}_{t}` and
    /// `perturbation_{name}_regulation_selector_{r}_{t}`. Here `name` is the declared
    /// perturbation name, and `v`, `r`, `t` are `VariableId::to_index()`.
    fn mk_perturbation_symbols(
        problem: &InferenceProblem,
    ) -> BTreeMap<String, BTreeMap<PerturbedElement, PerturbationSymbol>> {
        problem
            .perturbations()
            .map(|name| {
                let entries = problem
                    .get_perturbation(name.as_str())
                    .expect("Correctness violation: Unknown perturbation.");
                let symbols = entries
                    .iter()
                    .filter_map(|(element, entry)| {
                        let (prefix, suffix) = match element {
                            PerturbedElement::Variable(var) => (
                                format!("perturbation_{name}"),
                                format!("{}", var.to_index()),
                            ),
                            PerturbedElement::Regulation { regulator, target } => (
                                format!("perturbation_{name}_regulation"),
                                format!("{}_{}", regulator.to_index(), target.to_index()),
                            ),
                        };
                        let atom = (entry.value == PerturbationValue::Inferred).then(|| {
                            let symbol = format!("{prefix}_value_{suffix}");
                            problem[element.value_variable()].new_const(symbol.as_str())
                        });
                        let selector = (entry.mode == PerturbationMode::May).then(|| {
                            let symbol = format!("{prefix}_selector_{suffix}");
                            Bool::new_const(symbol.as_str())
                        });
                        if atom.is_none() && selector.is_none() {
                            return None;
                        }
                        Some((*element, PerturbationSymbol { atom, selector }))
                    })
                    .collect();
                (name, symbols)
            })
            .collect()
    }

    /// A static helper which creates one free atom for each variable value in a specific state.
    ///
    /// Note that the naming is deterministic, i.e., calling this method multiple times
    /// with the same `problem` and `variable` produces the same set of atoms.
    fn mk_state_atoms(problem: &InferenceProblem, state: &str) -> BTreeMap<VariableId, TypedAst> {
        problem
            .variables()
            .map(|var| {
                let name = format!("state_{}_{}", state, var.to_index());
                (var, problem[var].new_const(name.as_str()))
            })
            .collect()
    }

    /// Retrieve a set of names of all fn declaration that are valid uninterpreted update
    /// functions.
    ///
    /// Fully specified updates have no SMT `FuncDecl` and are not included. This is useful
    /// since all defined SMT constants are by design uninterpreted functions, and we need
    /// to distinguish them from actual update functions sometimes.
    pub fn valid_update_fn_names(&self) -> HashSet<String> {
        self.update_functions
            .values()
            .filter_map(|func| func.as_uninterpreted())
            .map(|func| func.name())
            .collect()
    }
}
