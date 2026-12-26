use crate::smt_solver::{
    DynEnumerationExtension, DynSolverExtension, EnumerationExtension, SoftConstraintStrategy,
    SolverExtension,
};
use anyhow::bail;
use either::Either;
use log::{debug, info, trace};
use num_rational::BigRational;
use std::time::Instant;
use z3::ast::{Bool, Dynamic};
use z3::{Model, SatResult, Symbol};

/// Internal abstraction wrapping either [`z3::Solver`] or [`z3::Optimize`] depending on
/// given [`SoftConstraintStrategy`]. The default behavior can be modified by providing
/// various [`crate::smt_solver::SolverExtension`] implementations.
pub struct Solver {
    /// The internal solver implementation is chosen based on the `soft_constraint_strategy`.
    inner: Either<z3::Solver, z3::Optimize>,
    /// Indicate what should happen when the solver encounters a soft constraint.
    soft_constraint_strategy: SoftConstraintStrategy,
    /// List of solver extensions. The order of extensions is important, because it changes
    /// the order in which asserts are enforced and which models are accepted/rejected.
    extensions: Vec<DynSolverExtension>,
    /// Optional enumeration extension. It runs after all regular `extensions`, and is attached
    /// after the solver is constructed, but before any assertion is made
    /// (see [`Solver::attach_enumeration`]).
    enumeration: Option<DynEnumerationExtension>,
    /// Internal storage for remembering asserted soft constraints (Z3 cannot give us this back).
    soft_constraints: Vec<(Bool, u32, BigRational)>,
    /// Internal storage for remembering hard constraints (we can request this from Z3, but it
    /// might be useful to have a local copy).
    hard_constraints: Vec<Bool>,
}

// TODO: We should add an option to reinitialize the solver after each check iteration (as we had for
//       lazy monotonicity before).
impl Solver {
    /// Construct a new [`Solver`] with the given soft-constraint strategy and extensions.
    ///
    /// Extensions are loaded in registration order via [`SolverExtension::on_load`]. The
    /// extension list is then immutable.
    ///
    /// # Errors
    ///
    /// Returns an error if any extension's `on_load` hook fails. In that case no [`Solver`]
    /// is returned (partially initialized extensions and the inner Z3 solver are dropped).   
    ///
    // TODO:
    //  Eventually, I would turn this into a builder; We will probably be adding other
    //  options later, so it may not be feasible to keep it all as constructor parameters.
    //  One point that needs to be preserved is that once the solver is built, the list of
    //  extensions is immutable.
    //
    // TODO: Maybe we should check that the provided extensions are "compatible"? I.e., that there
    //       is no more than one monotonicity extension, etc.
    pub fn new(
        soft_constraint_strategy: SoftConstraintStrategy,
        mut extensions: Vec<DynSolverExtension>,
    ) -> anyhow::Result<Self> {
        // Phase 1: Create solver based on the chosen strategy:
        let inner = match soft_constraint_strategy {
            SoftConstraintStrategy::FORBIDDEN
            | SoftConstraintStrategy::IGNORED
            | SoftConstraintStrategy::HARD => Either::Left(z3::Solver::new()),
            SoftConstraintStrategy::ENFORCED => Either::Right(z3::Optimize::new()),
        };

        info!(
            "Created solver with soft constraint strategy `{:?}` and {} extension(s).",
            soft_constraint_strategy,
            extensions.len()
        );
        let names = extensions.iter().map(|it| it.name()).collect::<Vec<_>>();
        debug!("Solver extensions: {names:?}.");

        // Phase 2: Initialize all extensions in the order in which they are registered.
        for e in &mut extensions {
            e.on_load(&inner)?;
        }

        Ok(Solver {
            inner,
            soft_constraint_strategy,
            soft_constraints: Vec::new(),
            hard_constraints: Vec::new(),
            extensions,
            enumeration: None,
        })
    }

    /// Bias the solver towards the given value of each atom. A heuristic only: it changes which
    /// model a check returns, never whether it is SAT.
    ///
    /// Uses Z3's initial values and, on the [`z3::Solver`] backend, a phase-bias user propagator.
    /// [`z3::Optimize`] has no user propagators, so the bias is weaker under
    /// [`SoftConstraintStrategy::ENFORCED`].
    ///
    /// Note that internally, the propagator switches Z3 to its incremental solver already for the
    /// first check (instead of the non-incremental, tactic-based one), which can change the solving
    /// time and the model found.
    ///
    /// # Panics
    ///
    /// If called more than once on the [`z3::Solver`] backend.
    pub fn bias_atoms(&mut self, atoms: &[(Bool, bool)]) {
        for (atom, value) in atoms {
            let value = Bool::from_bool(*value);
            match &self.inner {
                Either::Left(solver) => solver.set_initial_value(atom, &value),
                Either::Right(optimize) => optimize.set_initial_value(atom, &value),
            }
        }
        // The propagator also makes Z3 use initial values in the first check.
        if let Either::Left(solver) = &self.inner {
            solver.set_phase_bias(atoms);
        }
        debug!("Biased {} atom(s).", atoms.len());
    }

    /// Attach an [`EnumerationExtension`] to this solver. Once attached, every model returned
    /// by [`Solver::check`] or [`Solver::check_with_assumptions`] is blocked for all subsequent
    /// checks (see [`Solver::check`], [`Solver::check_with_assumptions`] and
    /// [`Solver::check_enumerate`]).
    ///
    /// The extension must be attached before anything is asserted, so that (like regular
    /// extensions) it is notified about every assertion.
    ///
    /// # Errors
    ///
    /// Fails if an enumeration extension is already attached, if the solver already contains
    /// some (hard or soft) assertions, or if the extension fails to load. In such case,
    /// the extension is not attached.
    pub fn attach_enumeration(
        &mut self,
        mut extension: DynEnumerationExtension,
    ) -> anyhow::Result<()> {
        if self.enumeration.is_some() {
            bail!("An enumeration extension is already attached to this solver");
        }
        if !self.hard_constraints.is_empty() || !self.soft_constraints.is_empty() {
            bail!("An enumeration extension must be attached before any assertion is made");
        }

        extension.on_load(&self.inner)?;
        debug!("Attached enumeration extension `{}`.", extension.name());
        self.enumeration = Some(extension);
        Ok(())
    }

    /// Reference the attached enumeration extension, or `None` if no enumeration extension
    /// is attached.
    pub fn enumeration_extension(&self) -> Option<&dyn EnumerationExtension> {
        self.enumeration.as_deref()
    }

    /// Iterate over all extensions of this solver in the order in which they are processed:
    /// the regular extensions in registration order, then the enumeration extension
    /// (if attached; see also [`Solver::enumeration_extension`]).
    pub fn extensions(&self) -> impl Iterator<Item = &dyn SolverExtension> {
        let regular = self.extensions.iter().map(|it| it.as_ref());
        let enumeration = self
            .enumeration
            .iter()
            .map(|it| it.as_ref() as &dyn SolverExtension);
        regular.chain(enumeration)
    }

    /// Mutable variant of [`Solver::extensions`] (same order).
    fn extensions_mut(&mut self) -> impl Iterator<Item = &mut dyn SolverExtension> {
        let regular = self.extensions.iter_mut().map(|it| it.as_mut());
        let enumeration = self
            .enumeration
            .iter_mut()
            .map(|it| it.as_mut() as &mut dyn SolverExtension);
        regular.chain(enumeration)
    }

    /// Reference the *first* extension (in the order of [`Solver::extensions`], i.e., including
    /// the enumeration extension) that matches the requested type, or `None` if no such
    /// extension is registered.
    pub fn find_extension<T: SolverExtension>(&self) -> Option<&T> {
        self.extensions().find_map(|it| it.downcast_ref::<T>())
    }

    /// Mutable reference to the *first* extension (in the order of [`Solver::extensions`])
    /// that matches the requested type, or `None` if no such extension is registered.
    pub fn find_extension_mut<T: SolverExtension>(&mut self) -> Option<&mut T> {
        self.extensions_mut().find_map(|it| it.downcast_mut::<T>())
    }

    /// Returns true if this [`Solver`] is backed by [`z3::Optimize`]. Note that whether
    /// optimization is actually applied also depends on the chosen [`SoftConstraintStrategy`].
    pub fn uses_optimization(&self) -> bool {
        self.inner.is_right()
    }

    /// Returns the [`SoftConstraintStrategy`] used by this solver.
    ///
    /// Note that when [`SoftConstraintStrategy::ENFORCED`] is selected, the inner solver must be
    /// [`z3::Optimize`], otherwise runtime error will be thrown when the first soft constraint
    /// is introduced.
    pub fn soft_constraint_strategy(&self) -> SoftConstraintStrategy {
        self.soft_constraint_strategy
    }

    /// Raw access to the inner Z3 solver. *WARNING: Directly modifying the inner solver can
    /// break internal invariants of the solver or its extensions.*
    pub fn inner(&self) -> &Either<z3::Solver, z3::Optimize> {
        &self.inner
    }

    /// Lower bound of the `objective_id`-th optimization objective, if this solver is backed
    /// by [`z3::Optimize`] ([`SoftConstraintStrategy::ENFORCED`]). Returns `None` for the
    /// plain [`z3::Solver`] backend.
    pub fn get_lower(&self, objective_id: u32) -> Option<Dynamic> {
        match self.inner.as_ref() {
            Either::Left(_) => None,
            Either::Right(optimize) => optimize.get_lower(objective_id),
        }
    }

    /// Upper bound of the `objective_id`-th optimization objective, if this solver is backed
    /// by [`z3::Optimize`] ([`SoftConstraintStrategy::ENFORCED`]). Returns `None` for the
    /// plain [`z3::Solver`] backend.
    pub fn get_upper(&self, objective_id: u32) -> Option<Dynamic> {
        match self.inner.as_ref() {
            Either::Left(_) => None,
            Either::Right(optimize) => optimize.get_upper(objective_id),
        }
    }

    /// Register a callback invoked for incremental models during optimization.
    /// Delegates to [`z3::Optimize::set_model_handler`]. Only one handler can be registered.
    ///
    /// Available only when [`SoftConstraintStrategy::ENFORCED`] is selected (and the inner
    /// solver is [`z3::Optimize`]).
    ///
    /// # Errors
    ///
    /// Returns an error for any non-`ENFORCED` strategy, rather than silently accepting a
    /// callback that can never run.
    pub fn register_model_handler(&self, callback: Box<dyn Fn(&Model)>) -> anyhow::Result<()> {
        match self.inner.as_ref() {
            Either::Right(optimize)
                if self.soft_constraint_strategy == SoftConstraintStrategy::ENFORCED =>
            {
                debug!("Registered model handler for incremental optimize results.");
                optimize.set_model_handler(callback);
                Ok(())
            }
            _ => bail!("Model handlers are only supported with SoftConstraintStrategy::ENFORCED"),
        }
    }

    /// Iterate over all soft assertions submitted to this solver via [`Solver::assert_soft`].
    ///
    /// This includes every successfully submitted soft formula, regardless of the [`SoftConstraintStrategy`] used.
    /// In particular, under [`SoftConstraintStrategy::IGNORED`] the formulas are stored here but not asserted to the
    /// inner solver.
    ///
    /// Use [`Solver::enforced_constraints`] to get all constraints enforced by the inner solver.
    pub fn soft_constraints(&self) -> impl Iterator<Item = &(Bool, u32, BigRational)> {
        self.soft_constraints.iter()
    }

    /// Iterate over all hard constraints that are enforced by this solver.
    ///
    /// Note that this does not cover any soft constraints, even if the
    /// [`SoftConstraintStrategy::HARD`] strategy is selected.
    pub fn hard_constraints(&self) -> impl Iterator<Item = &Bool> {
        self.hard_constraints.iter()
    }

    /// Iterate over the formulas this solver is **required** to satisfy.
    ///
    /// Depending on the [`SoftConstraintStrategy`] used, the returned formulas may differ:
    /// | Strategy    | Formulas |
    /// |-------------|----------|
    /// | `FORBIDDEN` | `hard_constraints`](Self::hard_constraints) only |
    /// | `IGNORED`   | [`hard_constraints`](Self::hard_constraints) only |
    /// | `HARD`      | hard constraints, then submitted soft formulas |
    /// | `ENFORCED`  | hard constraints, then submitted soft formulas |
    ///
    /// Do not use Z3 `get_assertions()` for this. Under `HARD` / `ENFORCED`, soft formulas are
    /// taken from the locally stored list, not from [`Self::hard_constraints`].
    ///
    /// TODO: Under [`SoftConstraintStrategy::ENFORCED`], a future version can evaluate each
    /// stored soft formula in the current model and yield only the ones that hold, instead of
    /// concatenating all of them.
    pub fn enforced_constraints(&self) -> impl Iterator<Item = &Bool> {
        let hard = self.hard_constraints.iter();

        // `Either` unifies the two iterator types (`Iter` vs `Chain<Iter, Map<...>>`)
        match self.soft_constraint_strategy {
            SoftConstraintStrategy::FORBIDDEN | SoftConstraintStrategy::IGNORED => {
                Either::Left(hard)
            }
            SoftConstraintStrategy::HARD | SoftConstraintStrategy::ENFORCED => Either::Right(
                hard.chain(self.soft_constraints.iter().map(|(formula, _, _)| formula)),
            ),
        }
    }

    /// Enforce a new hard constraint.
    ///
    /// # Errors
    ///
    /// The assertion itself cannot fail, but it can be rejected by any registered
    /// [`crate::smt_solver::SolverExtension`]. In such case, the solver is considered to be
    /// in an invalid state and should not be used anymore, because the assertion is
    /// "partially applied". It was seen by the inner solver and possibly some extensions,
    /// but not all of them.
    pub fn assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        match self.inner.as_ref() {
            Either::Left(_) => trace!("[assert] {formula}"),
            Either::Right(_) => trace!("[assert-optimize] {formula}"),
        }

        self.hard_constraints.push(formula.clone());

        // Phase 1: Actually apply the assertion.
        match self.inner.as_ref() {
            Either::Left(solver) => solver.assert(formula),
            Either::Right(solver) => solver.assert(formula),
        };

        // Phase 2: Go through all registered extensions and notify them of the assertion.
        for extension in self.extensions_mut() {
            extension.on_assert(formula)?;
        }

        Ok(())
    }

    /// Enforce a new soft constraint.
    ///
    /// # Errors
    ///
    /// The method fails if [`SoftConstraintStrategy::FORBIDDEN`] is selected, or if
    /// [`SoftConstraintStrategy::ENFORCED`] is selected but the inner solver is not
    /// [`z3::Optimize`]. Those failures happen before the solver is modified, so it can theoretically
    /// still be used. Just as [`Solver::assert`], the method can also fail if an extension
    /// rejects the assert, in which case the solver is considered to be in an invalid state
    /// and should not be used anymore.
    pub fn assert_soft(
        &mut self,
        formula: &Bool,
        class: u32,
        weight: &BigRational,
    ) -> anyhow::Result<()> {
        trace!(
            "[assert-soft][strategy:{:?};weight:{};class:{}] {formula}",
            self.soft_constraint_strategy, weight, class
        );

        // Reject before recording or asserting. A strategy mismatch must leave this solver usable.
        if self.soft_constraint_strategy == SoftConstraintStrategy::FORBIDDEN {
            bail!("This solver does not allow soft constraints");
        }
        if self.soft_constraint_strategy == SoftConstraintStrategy::ENFORCED && self.inner.is_left()
        {
            bail!("This solver cannot enforce soft constraints");
        }

        // Record only after the strategy has accepted the constraint. `IGNORED` still stores
        // the formula so extensions can react, but does not assert it.
        self.soft_constraints
            .push((formula.clone(), class, weight.clone()));

        // Phase 1: Depending on the soft constraint strategy, apply the assertion as
        // hard/soft/ignored.
        match self.soft_constraint_strategy {
            SoftConstraintStrategy::FORBIDDEN => {
                unreachable!("FORBIDDEN is rejected before the constraint is recorded")
            }
            SoftConstraintStrategy::IGNORED => {} // Do nothing (but do not return yet so that the extension can still react to the assertion)
            SoftConstraintStrategy::HARD => match self.inner.as_ref() {
                Either::Left(solver) => solver.assert(formula),
                Either::Right(solver) => solver.assert(formula),
            },
            SoftConstraintStrategy::ENFORCED => match self.inner.as_ref() {
                Either::Left(_) => {
                    unreachable!("ENFORCED without Optimize is rejected before recording")
                }
                Either::Right(solver) => {
                    solver.assert_soft(formula, weight.clone(), Some(Symbol::Int(class)))
                }
            },
        }

        // Phase 2: Go through all registered extensions and notify them of the assertion.
        for extension in self.extensions_mut() {
            extension.on_soft_assert(formula, class, weight)?;
        }

        Ok(())
    }

    /// Runs a single pre-check round across all registered extensions (including the
    /// enumeration extension, which goes last). Returns `true` if
    /// all extensions are "satisfied" with the current solver state and no new assertions
    /// were introduced.
    ///
    /// # Errors
    ///
    /// The method can fail if any extension fails during its pre-check call. This typically
    /// leaves the solver in an inconsistent state where it cannot be used anymore.
    fn pre_check(&mut self) -> anyhow::Result<bool> {
        // Stop at the first extension that requests new assertions. These are added only after
        // the loop, because the extensions remain borrowed while iterating.
        let mut hard_to_add = Vec::new();
        let mut soft_to_add = Vec::new();
        let mut source = "";
        for extension in self.extensions_mut() {
            source = extension.name();
            // Phase 1: Check and enforce hard constraints.
            hard_to_add = extension.pre_check()?;
            if !hard_to_add.is_empty() {
                break;
            }

            // Phase 2: Check and enforce soft constraints.
            soft_to_add = extension.pre_check_soft()?;
            if !soft_to_add.is_empty() {
                break;
            }
        }

        if !hard_to_add.is_empty() {
            info!(
                "Pre-check of `{source}` introduced {} assertion(s); repeating the pre-check.",
                hard_to_add.len()
            );
            for formula in hard_to_add {
                self.assert(&formula)?;
            }
            return Ok(false);
        }

        if !soft_to_add.is_empty() {
            info!(
                "Pre-check of `{source}` introduced {} soft assertion(s); repeating the pre-check.",
                soft_to_add.len()
            );
            for (formula, class, weight) in soft_to_add {
                self.assert_soft(&formula, class, &weight)?;
            }
            return Ok(false);
        }

        Ok(true)
    }

    /// Runs a single post-check round across all registered extensions (including the
    /// enumeration extension, which goes last). Returns `true` if
    /// all extensions are "satisfied" with the obtained [`Model`] and no new assertions
    /// were introduced.
    ///
    /// Note that this does not perform pre-check; i.e., new assertions are added to the solver,
    /// but their "effects" are not automatically applied.
    ///
    /// # Errors
    ///
    /// The method can fail if any extension fails during its post-check call. This typically
    /// leaves the solver in an inconsistent state where it cannot be used anymore.
    fn post_check(&mut self, model: &Model) -> anyhow::Result<bool> {
        // Stop at the first extension that requests new assertions. These are added only after
        // the loop, because the extensions remain borrowed while iterating.
        let mut hard_to_add = Vec::new();
        let mut soft_to_add = Vec::new();
        let mut source = "";
        for extension in self.extensions_mut() {
            source = extension.name();
            // Phase 1: Check and enforce hard constraints.
            hard_to_add = extension.post_check(model)?;
            if !hard_to_add.is_empty() {
                break;
            }

            // Phase 2: Check and enforce soft constraints.
            soft_to_add = extension.post_check_soft(model)?;
            if !soft_to_add.is_empty() {
                break;
            }
        }

        if !hard_to_add.is_empty() {
            info!(
                "Post-check of `{source}` introduced {} assertion(s); the model is spurious. Hard/soft assertions stored: {}/{}.",
                hard_to_add.len(),
                self.hard_constraints.len(),
                self.soft_constraints.len()
            );
            for formula in hard_to_add {
                self.assert(&formula)?;
            }
            return Ok(false);
        }

        if !soft_to_add.is_empty() {
            info!(
                "Post-check of `{source}` introduced {} soft assertion(s); the model is spurious. Hard/soft assertions stored: {}/{}.",
                soft_to_add.len(),
                self.hard_constraints.len(),
                self.soft_constraints.len()
            );
            for (formula, class, weight) in soft_to_add {
                self.assert_soft(&formula, class, &weight)?;
            }
            return Ok(false);
        }

        Ok(true)
    }

    /// Runs the "full solver check" (see [`Solver::check_with_assumptions`]) without any
    /// assumptions. Equivalent to `self.check_with_assumptions(&[])`.
    ///
    /// Returns `Ok(Some(model))` if SAT (after extensions accept the model), `Ok(None)` if
    /// UNSAT, and `Err` if an extension fails or Z3 returns [`SatResult::Unknown`].
    ///
    /// See [`Solver::check_with_assumptions`] for the exact semantics of the solver pipeline,
    /// extension lemmas and enumeration blocking.
    ///
    /// # Errors
    ///
    /// The method can fail if any extension fails during the pre-check or post-check phases, or
    /// if Z3 returns `UNKNOWN`. In the extension-failure case, the solver is in an inconsistent
    /// state and cannot be used anymore.
    ///
    /// TODO: A three-valued `CheckResult { Sat(Model), Unsat, Unknown }` is still possible, with
    /// `Err` reserved for extension failures. Prefer that if we later need to print `?` or
    /// distinguish "Z3 gave up" (solver still usable) from "extension left the solver invalid".
    pub fn check(&mut self) -> anyhow::Result<Option<Model>> {
        self.check_with_assumptions(&[])
    }

    /// Runs the "full solver check", including all solver extension effects, under the given
    /// temporary `assumptions`.
    ///
    /// An assumption is only required to hold for **this** check: it is not stored in the
    /// solver, it is not part of the assertions seen by extensions, and it does not affect
    /// subsequent checks. In particular, `Ok(None)` can mean UNSAT only under the assumptions,
    /// and the solver stays usable for later checks (with the same or different assumptions).
    ///
    /// Returns `Ok(Some(model))` if SAT (after extensions accept the model), `Ok(None)` if
    /// UNSAT (possibly only under the assumptions), and `Err` if an extension fails or Z3
    /// returns [`SatResult::Unknown`].
    ///
    /// The whole pipeline is preserved under assumptions: pre-check and post-check run as in
    /// [`Solver::check`], and any assertions introduced by extensions while checking (eager or
    /// lazy lemmas, hard or soft) are **permanent** and remain asserted for later checks. If a
    /// post-check introduces new assertions, the check is repeated with the same assumptions
    /// until a verified model is found or the solver is UNSAT under the assumptions.
    ///
    /// If an [`EnumerationExtension`] is attached (see [`Solver::attach_enumeration`]), its
    /// limit is checked before solving: once [`EnumerationExtension::limit_reached`] holds,
    /// the method returns `Ok(None)` without calling Z3, regardless of the assumptions.
    /// Otherwise, the verified model is passed to [`EnumerationExtension::on_solution`], and
    /// the returned blocking clause is asserted **permanently** before the model is returned.
    /// Repeated calls therefore enumerate solutions across assumptions. With an enumeration
    /// extension attached, `Ok(None)` means "no solution satisfies the permanent assertions
    /// plus the assumptions, or the limit has been reached". See also
    /// [`Solver::check_enumerate`] (which does not use assumptions).
    ///
    /// # Errors
    ///
    /// The method can fail if any extension fails during the pre-check or post-check phases, or
    /// if Z3 returns `UNKNOWN`. In the extension-failure case, the solver is in an inconsistent
    /// state and cannot be used anymore.
    pub fn check_with_assumptions(
        &mut self,
        assumptions: &[Bool],
    ) -> anyhow::Result<Option<Model>> {
        if let Some(enumeration) = self.enumeration.as_ref()
            && enumeration.limit_reached()
        {
            info!(
                "Enumeration: the limit was reached after {} solution(s); skipping the check.",
                enumeration.solutions_found()
            );
            return Ok(None);
        }

        loop {
            // Phase 1: Apply pre-check until "fixed point" (all extensions introduced all
            // requested assertions).
            while !self.pre_check()? {}

            // Phase 2: Actually call the solver to get a SAT/UNSAT result and a model.
            let start = Instant::now();
            if assumptions.is_empty() {
                info!("Calling the Z3 solver...");
            } else {
                info!(
                    "Calling the Z3 solver with {} assumption(s)...",
                    assumptions.len()
                );
            }
            let sat_result = match self.inner.as_ref() {
                Either::Left(solver) if assumptions.is_empty() => solver.check(),
                Either::Left(solver) => solver.check_assumptions(assumptions),
                Either::Right(solver) => solver.check(assumptions),
            };
            let elapsed = start.elapsed();

            let model = match sat_result {
                SatResult::Unsat => {
                    info!("Z3 returned `UNSAT` in {elapsed:?}. Terminating as UNSAT.");
                    return Ok(None);
                }
                SatResult::Unknown => {
                    let reason = match self.inner.as_ref() {
                        Either::Left(solver) => solver.get_reason_unknown(),
                        Either::Right(optimize) => optimize.get_reason_unknown(),
                    };
                    match reason {
                        Some(reason) => {
                            info!("Z3 returned `UNKNOWN` in {elapsed:?}: {reason}.");
                            bail!("Z3 returned UNKNOWN: {reason}");
                        }
                        None => {
                            info!("Z3 returned `UNKNOWN` in {elapsed:?}.");
                            bail!("Z3 returned UNKNOWN");
                        }
                    }
                }
                SatResult::Sat => {
                    info!("Z3 returned `SAT` in {elapsed:?}. Proceeding to post-check.");
                    match self.inner.as_ref() {
                        Either::Left(solver) => solver.get_model(),
                        Either::Right(solver) => solver.get_model(),
                    }
                    .expect("Model must exist when solver returns SAT.")
                }
            };

            // Phase 3: Apply post-check. This is not a cycle, because as soon as new assertions
            // are introduced, we want to re-run pre-check and solving.
            if self.post_check(&model)? {
                info!(
                    "Post-check passed; the model is verified. Hard/soft assertions stored: {}/{}.",
                    self.hard_constraints.len(),
                    self.soft_constraints.len()
                );

                // Phase 4: Exclude the verified solution from subsequent checks
                // if an enumeration extension is attached.
                if let Some(enumeration) = self.enumeration.as_mut()
                    && let Some(blocking_clause) = enumeration.on_solution(&model)?
                {
                    self.assert(&blocking_clause)?;
                }

                return Ok(Some(model));
            }
        }
    }

    /// Enumerate solutions using the attached [`EnumerationExtension`], passing each one to the
    /// `handler`, together with its index (starting at 1). This is equivalent to calling
    /// [`Solver::check`] until it returns `Ok(None)`, i.e., until there are no more solutions
    /// or the limit of the enumeration extension is reached.
    ///
    /// Returns the total number of solutions found by the enumeration extension (this
    /// includes solutions returned by earlier [`Solver::check`] calls).
    ///
    /// # Errors
    ///
    /// Fails if no enumeration extension is attached, if any [`Solver::check`] call fails,
    /// or if the `handler` fails (the enumeration then stops immediately).
    pub fn check_enumerate(
        &mut self,
        mut handler: impl FnMut(&Solver, &Model, usize) -> anyhow::Result<()>,
    ) -> anyhow::Result<usize> {
        if self.enumeration.is_none() {
            bail!("Solver::check_enumerate requires an attached enumeration extension");
        }

        while let Some(model) = self.check()? {
            let index = self
                .enumeration_extension()
                .map_or(0, |it| it.solutions_found());
            handler(self, &model, index)?;
        }

        let enumeration = self
            .enumeration_extension()
            .expect("Correctness violation: Enumeration extension must be attached.");
        let found = enumeration.solutions_found();
        if enumeration.limit_reached() {
            info!("Enumeration: stopped at the limit after {found} solution(s).");
        } else {
            info!("Enumeration: exhausted all {found} solution(s).");
        }
        Ok(found)
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use num_traits::One;

    fn hard_and_soft() -> (Bool, Bool) {
        (Bool::new_const("h"), Bool::new_const("s"))
    }

    fn collect_enforced_constraints(solver: &Solver) -> Vec<Bool> {
        solver.enforced_constraints().cloned().collect()
    }

    // Test Solver::enforced_constraints() for SoftConstraintStrategy::FORBIDDEN.
    // It never receives soft assertions (that would error), so only the hard constraints
    // should appear.
    #[test]
    fn enforced_constraints_forbidden_are_hard_only() -> anyhow::Result<()> {
        let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![])?;
        let (hard, _soft) = hard_and_soft();
        solver.assert(&hard)?;
        assert_eq!(collect_enforced_constraints(&solver), vec![hard]);
        Ok(())
    }

    // Test Solver::enforced_constraints() for SoftConstraintStrategy::IGNORED.
    // IGNORED still records submitted softs, but they should not be enforced.
    #[test]
    fn enforced_constraints_ignored_skip_submitted_softs() -> anyhow::Result<()> {
        let mut solver = Solver::new(SoftConstraintStrategy::IGNORED, vec![])?;
        let (hard, soft) = hard_and_soft();
        solver.assert(&hard)?;
        solver.assert_soft(&soft, 0, &BigRational::one())?;
        assert_eq!(collect_enforced_constraints(&solver), vec![hard]);
        assert_eq!(solver.soft_constraints().count(), 1);
        Ok(())
    }

    // Test Solver::enforced_constraints() for SoftConstraintStrategy::HARD.
    // HARD treats submitted softs as required, so both should be enforced.
    #[test]
    fn enforced_constraints_hard_includes_submitted_softs() -> anyhow::Result<()> {
        let mut solver = Solver::new(SoftConstraintStrategy::HARD, vec![])?;
        let (hard, soft) = hard_and_soft();
        solver.assert(&hard)?;
        solver.assert_soft(&soft, 0, &BigRational::one())?;
        assert_eq!(collect_enforced_constraints(&solver), vec![hard, soft]);
        Ok(())
    }

    // Test Solver::enforced_constraints() for SoftConstraintStrategy::ENFORCED.
    // ENFORCED currently concatenates all stored softs, so both should be enforced.
    #[test]
    fn enforced_constraints_enforced_includes_submitted_softs() -> anyhow::Result<()> {
        let mut solver = Solver::new(SoftConstraintStrategy::ENFORCED, vec![])?;
        let (hard, soft) = hard_and_soft();
        solver.assert(&hard)?;
        solver.assert_soft(&soft, 0, &BigRational::one())?;
        assert_eq!(collect_enforced_constraints(&solver), vec![hard, soft]);
        Ok(())
    }

    // Test Solver::get_lower() and Solver::get_upper() for SoftConstraintStrategy::HARD.
    // HARD uses the plain z3::Solver backend, so no objectives, and a model handler cannot run.
    #[test]
    fn get_bounds_unavailable_on_plain_solver() -> anyhow::Result<()> {
        let solver = Solver::new(SoftConstraintStrategy::HARD, vec![])?;
        assert!(solver.get_lower(0).is_none());
        assert!(solver.get_upper(0).is_none());
        let err = solver
            .register_model_handler(Box::new(|_| {}))
            .expect_err("handler requires ENFORCED");
        assert!(err.to_string().contains("ENFORCED"));
        Ok(())
    }

    // Test Solver::register_model_handler() for SoftConstraintStrategy::ENFORCED.
    // ENFORCED delegates to z3::Optimize, so bounds exist after a soft check, and a handler
    // can be registered (it may also run during check).
    #[test]
    fn get_bounds_and_handler_available_on_optimize() -> anyhow::Result<()> {
        use std::sync::Arc;
        use std::sync::atomic::{AtomicBool, Ordering};

        let mut solver = Solver::new(SoftConstraintStrategy::ENFORCED, vec![])?;
        let called = Arc::new(AtomicBool::new(false));
        let called_clone = Arc::clone(&called);
        solver.register_model_handler(Box::new(move |_| {
            called_clone.store(true, Ordering::SeqCst);
        }))?;

        let soft = Bool::new_const("s");
        solver.assert_soft(&soft, 0, &BigRational::one())?;
        assert!(solver.check()?.is_some());
        assert!(solver.get_lower(0).is_some());
        assert!(solver.get_upper(0).is_some());
        assert!(called.load(Ordering::SeqCst));
        Ok(())
    }

    // An assumption applies only to its check on both backends (`z3::Solver` and
    // `z3::Optimize`). The solver stays usable without the assumption afterwards.
    #[test]
    fn check_with_assumptions_is_temporary_on_both_backends() -> anyhow::Result<()> {
        use crate::smt_solver::utils::model_eval_bool;

        for strategy in [
            SoftConstraintStrategy::FORBIDDEN,
            SoftConstraintStrategy::IGNORED,
            SoftConstraintStrategy::HARD,
            SoftConstraintStrategy::ENFORCED,
        ] {
            let a = Bool::new_const("a");
            let mut solver = Solver::new(strategy, vec![])?;
            solver.assert(&a)?;

            // A contradictory assumption makes this check return None.
            assert!(solver.check_with_assumptions(&[a.not()])?.is_none());

            // The assumption is not stored: the same check without it is SAT again.
            let model = solver
                .check()?
                .expect("solver must remain usable after UNSAT under assumptions");
            assert!(model_eval_bool(&a, &model));

            // A consistent assumption is satisfied by the returned model.
            let model = solver
                .check_with_assumptions(std::slice::from_ref(&a))?
                .expect("`a` holds, so the check under `a` must be SAT");
            assert!(model_eval_bool(&a, &model));

            // Contradictory assumptions are also just UNSAT for this call.
            assert!(
                solver
                    .check_with_assumptions(&[a.clone(), a.not()])?
                    .is_none()
            );
            assert!(solver.check()?.is_some());

            // Nothing from the assumptions became a permanent assertion.
            assert_eq!(solver.hard_constraints().count(), 1);
        }
        Ok(())
    }

    // A rejected soft constraint must not be stored. The solver stays usable afterwards.
    #[test]
    fn assert_soft_forbidden_does_not_record_constraint() -> anyhow::Result<()> {
        let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![])?;
        let (hard, soft) = hard_and_soft();
        solver.assert(&hard)?;

        let err = solver
            .assert_soft(&soft, 0, &BigRational::one())
            .expect_err("FORBIDDEN rejects soft constraints");
        assert!(err.to_string().contains("does not allow soft constraints"));
        assert_eq!(solver.soft_constraints().count(), 0);
        assert_eq!(collect_enforced_constraints(&solver), vec![hard]);
        assert!(solver.check()?.is_some());
        Ok(())
    }
}
