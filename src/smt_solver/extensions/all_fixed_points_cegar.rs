//! CEGAR for `all_fixed_points` properties. Each property comes as templates over fresh
//! counterexample atoms `X`: `is_fixed_point(X)` and `violates_property(X)` (`when` holds, `then`
//! does not). Each round decodes the candidate network like the CLI, searches each property's
//! counterexamples in an auxiliary solver, and blocks every counterexample `c` with the exact lemma
//! `!is_fixed_point(c)`.
//!
//! A counterexample `c` may violate several properties of the same perturbation, so the known
//! counterexamples are kept per perturbation, each with the properties it violates. Each new `c`
//! gets one lemma: hard if it violates a hard property, otherwise one soft lemma per class with the
//! summed weights of the violated soft properties.
//!
//! Hard properties are checked in `post_check`, soft ones in `post_check_soft` (called only when
//! `post_check` returned nothing), so a counterexample found by a soft property violates no hard
//! one.
//!
//! Must run after lazy monotonicity and after the trap-space extension (see `decode_candidate`);
//! `ProblemEncoder::prepare` puts it last.

use crate::smt_solver::utils::{
    FunctionApplications, IntFunction, TypedAst, collect_function_applications, decode_function,
    extract_function_applications, model_eval_bool, specialize_formula,
};
use crate::smt_solver::{FunctionDataRegistry, QuietSegment, SolverExtension};
use anyhow::bail;
use linked_hash_set::LinkedHashSet;
use log::info;
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;
use z3::ast::{Ast, Bool, Dynamic, Int};
use z3::{Model, SatResult};

/// The default maximum number of counterexamples found per property in one round.
pub const DEFAULT_MAX_CEX_PER_PROP_PER_ROUND: usize = 100;

/// Called with every candidate that CEGAR rejects: the model, the decoded update functions it
/// checked (see [`AllFixedPointsCegarExtension::decode_candidate`]), and the new counterexamples
/// per property label (valuations of `X`, in variable order). See
/// [`AllFixedPointsCegarExtension::set_candidate_handler`].
pub type CandidateHandler =
    Box<dyn FnMut(&Model, &BTreeMap<String, IntFunction>, &[(String, Vec<Vec<u32>>)])>;

/// One `all_fixed_points` property: its formula templates (see the module documentation) and
/// soft metadata.
///
/// The templates contain the uninterpreted update functions and perturbation symbols, which get
/// specialized to the candidate network in each round.
#[derive(Debug)]
pub struct AllFixedPointsProperty {
    /// A label for logging (the property name, with its perturbation if any).
    label: String,
    /// The perturbation of the property (`None` for the wild type). The known counterexamples
    /// are recorded once per perturbation.
    perturbation: Option<String>,
    /// The counterexample atoms `X` (one per network variable) with their domains.
    counterexample_atoms: Vec<(TypedAst, (u32, u32))>,
    /// Template: `X` is a fixed point.
    is_fixed_point: Bool,
    /// Template: `X` satisfies `when`, but not `then`.
    violates_property: Bool,
    /// The constants (other than `X` and the update functions) that the templates mention,
    /// e.g. perturbation selectors and inferred values. They are fixed to their model values.
    /// Filled by [`AllFixedPointsCegarExtension::new`].
    candidate_constants: Vec<Dynamic>,
    /// `(priority_class, weight)` of a soft property; `None` if it is hard.
    soft: Option<(u32, BigRational)>,
}

/// A counterexample found so far, with its lemma `!is_fixed_point(c)` and the properties (indices)
/// of its perturbation that it violates.
#[derive(Debug)]
struct KnownCounterexample {
    lemma: Bool,
    violated: Vec<usize>,
}

/// A [`SolverExtension`] enforcing `all_fixed_points` properties by CEGAR (see the module
/// documentation). One instance holds all properties of a problem.
pub struct AllFixedPointsCegarExtension {
    /// The uninterpreted update functions with their monotone arguments.
    function_data: Rc<FunctionDataRegistry>,
    /// The applications of `function_data` in all assertions, hard and soft.
    ///
    // TODO: A temporary copy of the function applications, until they are tracked centrally.
    // TODO: Under `IGNORED`, the CLI decoder skips soft assertions (`enforced_constraints`), so
    //       the decoded network can differ from this one at points only ignored soft constraints
    //       mention; `ProblemEncoder::into_solver` therefore rejects `IGNORED` with this extension.
    function_applications: FunctionApplications,
    properties: Vec<AllFixedPointsProperty>,
    /// The counterexamples found so far grouped by perturbation (`None` for the wild type). Each
    /// entry is a map from valuation of `X` to its (lemma, violated properties). Keyed by
    /// perturbation first, because the same valuation has a different lemma under different
    /// dynamics.
    known_counterexamples: BTreeMap<Option<String>, BTreeMap<Vec<u32>, KnownCounterexample>>,
    max_cex_per_prop_per_round: usize,
    /// The number of candidates checked so far (for logging).
    candidates_checked: usize,
    /// See [`Self::set_candidate_handler`].
    candidate_handler: Option<CandidateHandler>,
}

impl AllFixedPointsCegarExtension {
    /// Create the extension for the uninterpreted update functions in `function_data` and the
    /// `all_fixed_points` `properties` to check.
    pub fn new(
        function_data: Rc<FunctionDataRegistry>,
        properties: Vec<AllFixedPointsProperty>,
    ) -> Self {
        let function_names = function_data
            .functions()
            .map(|function| function.name())
            .collect::<HashSet<_>>();

        let known_counterexamples = properties
            .iter()
            .map(|property| (property.perturbation.clone(), BTreeMap::new()))
            .collect();
        let properties = properties
            .into_iter()
            .map(|mut property| {
                let atoms = property
                    .counterexample_atoms
                    .iter()
                    .map(|(atom, _)| Dynamic::from(atom.clone()))
                    .collect::<HashSet<_>>();
                property.candidate_constants = extract_function_applications(&property.query())
                    .into_iter()
                    .filter(|it| {
                        it.decl().arity() == 0
                            && !atoms.contains(it)
                            && !function_names.contains(it.decl().name().as_str())
                    })
                    .collect();
                property
            })
            .collect();

        // Prepare the empty collections for the function applications that will be collected.
        let function_applications = function_data
            .functions()
            .map(|function| (function.name().to_string(), LinkedHashSet::new()))
            .collect();

        AllFixedPointsCegarExtension {
            function_data,
            function_applications,
            properties,
            known_counterexamples,
            max_cex_per_prop_per_round: DEFAULT_MAX_CEX_PER_PROP_PER_ROUND,
            candidates_checked: 0,
            candidate_handler: None,
        }
    }

    /// The maximum number of counterexamples found per property in one round (at least 1;
    /// default [`DEFAULT_MAX_CEX_PER_PROP_PER_ROUND`]).
    pub fn set_max_cex_per_prop_per_round(&mut self, max_cex_per_prop_per_round: usize) {
        assert!(
            max_cex_per_prop_per_round > 0,
            "Precondition violation: At least one counterexample per round."
        );
        self.max_cex_per_prop_per_round = max_cex_per_prop_per_round;
    }

    /// Call `handler` with every candidate that this extension rejects, before its lemmas are
    /// returned (never with an accepted model). The model is only available during the call.
    pub fn set_candidate_handler(&mut self, handler: CandidateHandler) {
        self.candidate_handler = Some(handler);
    }

    /// The properties, for reporting (see [`Self::count_violating_fixed_points`]).
    pub fn properties(&self) -> &[AllFixedPointsProperty] {
        &self.properties
    }

    /// The known counterexamples that violate `property` (an index in [`Self::properties`]) and
    /// are fixed points of `model`; for an accepted candidate, all its violating fixed points.
    pub fn count_violating_fixed_points(&self, property: usize, model: &Model) -> usize {
        let perturbation = &self.properties[property].perturbation;
        self.known_counterexamples[perturbation]
            .values()
            .filter(|known| {
                known.violated.contains(&property) && !model_eval_bool(&known.lemma, model)
            })
            .count()
    }

    /// The soft lemmas asserted so far, as `(priority_class, weight, violated in model)`, for
    /// reporting.
    pub fn soft_lemmas(&self, model: &Model) -> Vec<(u32, BigRational, bool)> {
        let mut result = Vec::new();
        for known in self
            .known_counterexamples
            .values()
            .flat_map(|it| it.values())
        {
            if let Some(costs) = self.soft_costs(&known.violated) {
                let violated = !model_eval_bool(&known.lemma, model);
                result.extend(
                    costs
                        .into_iter()
                        .map(|(class, weight)| (class, weight, violated)),
                );
            }
        }
        result
    }

    /// The cost of a counterexample violating the `violated` properties: the total weight per
    /// priority class, or `None` if one of them is hard (the lemma is hard).
    fn soft_costs(&self, violated: &[usize]) -> Option<BTreeMap<u32, BigRational>> {
        let mut costs = BTreeMap::new();
        for index in violated {
            let (class, weight) = self.properties[*index].soft.as_ref()?;
            *costs.entry(*class).or_insert_with(BigRational::zero) += weight;
        }
        Some(costs)
    }

    /// One round over the hard (`soft = false`) or the soft properties: find and record the new
    /// counterexamples of the candidate in `model`; returns their lemmas and violated properties.
    ///
    /// Soft queries exclude the known counterexamples of their perturbation (already charged).
    /// Hard queries only exclude those of this round: a known one cannot return, because its lemma
    /// holds in the model (see the decoding assumption on `decode_candidate`).
    fn refine(&mut self, model: &Model, soft: bool) -> anyhow::Result<Vec<(Bool, Vec<usize>)>> {
        // Nothing to check: skip decoding the candidate.
        if !self.properties.iter().any(|it| it.soft.is_some() == soft) {
            return Ok(Vec::new());
        }
        let functions = self.decode_candidate(model)?;

        // The result: the lemma and violated properties of each new counterexample.
        let mut new = Vec::new();
        // Hard round only: this round's counterexamples with their perturbation, so that the next
        // hard properties of the same perturbation do not find them again.
        let mut found_this_round: Vec<(&Option<String>, Vec<u32>)> = Vec::new();
        // For the candidate handler: the new counterexamples per property label.
        let mut reported = Vec::new();

        for property in &self.properties {
            if property.soft.is_some() != soft {
                continue;
            }
            let perturbation = &property.perturbation;

            // Search up to the cap of new counterexamples of this property.
            // Exclude the known counterexamples of this perturbation (if soft, already charged).
            let excluded = if soft {
                // Those with a hard lemma can no longer be fixed points.
                self.known_counterexamples[perturbation]
                    .iter()
                    .filter(|(_, known)| self.soft_costs(&known.violated).is_some())
                    .map(|(counterexample, _)| counterexample)
                    .collect::<Vec<_>>()
            } else {
                found_this_round
                    .iter()
                    .filter(|(it, _)| *it == perturbation)
                    .map(|(_, counterexample)| counterexample)
                    .collect()
            };
            let counterexamples = property.find_counterexamples(
                &functions,
                model,
                self.max_cex_per_prop_per_round,
                &excluded,
            )?;
            if counterexamples.is_empty() {
                continue;
            }
            info!(
                "CEGAR: round {}, `{}` has {} new fixed-point counterexample(s).",
                self.candidates_checked,
                property.label,
                counterexamples.len()
            );
            if self.candidate_handler.is_some() {
                reported.push((property.label.clone(), counterexamples.clone()));
            }

            // Record each one with its lemma and every property of the perturbation it violates
            // (not only this one), which decides its lemma kind and weights.
            for counterexample in counterexamples {
                let known = KnownCounterexample {
                    lemma: property.mk_lemma(&counterexample),
                    violated: self.violated_properties(perturbation, &counterexample),
                };
                new.push((known.lemma.clone(), known.violated.clone()));

                if !soft {
                    found_this_round.push((perturbation, counterexample.clone()));
                }
                let previous = self
                    .known_counterexamples
                    .get_mut(perturbation)
                    .expect("Correctness violation: Every perturbation has a set.")
                    .insert(counterexample, known);
                assert!(
                    previous.is_none(),
                    "Correctness violation: A known hard counterexample of `{}` was found again.",
                    property.label
                );
            }
        }

        if let Some(handler) = &mut self.candidate_handler
            && !reported.is_empty()
        {
            handler(model, &functions, &reported);
        }
        Ok(new)
    }

    /// The indices of the properties of `perturbation` that `counterexample` violates.
    fn violated_properties(
        &self,
        perturbation: &Option<String>,
        counterexample: &[u32],
    ) -> Vec<usize> {
        self.properties
            .iter()
            .enumerate()
            .filter(|(_, property)| {
                property.perturbation == *perturbation && property.is_violated_by(counterexample)
            })
            .map(|(index, _)| index)
            .collect()
    }

    /// Decode the candidate network that this extension checks: one [`IntFunction`] per
    /// uninterpreted update function, keyed by its name. It uses the shared decoding
    /// ([`decode_function`]), so it agrees with the CLI decoder
    /// (`ProblemEncoder::decode_update_functions`) on every point, but skips its printing cleanup.
    ///
    /// **Assumption: `model` is monotone at the collected points and satisfies the subspace
    /// specifications** (the assumption of [`decode_function`]), otherwise the decoding differs
    /// from the model at some point and known counterexamples can be found again (see
    /// `post_check`). Lazy extensions only ensure this in their own `post_check`, so this
    /// extension must run after lazy monotonicity and after the trap-space extension.
    pub fn decode_candidate(&self, model: &Model) -> anyhow::Result<BTreeMap<String, IntFunction>> {
        self.function_data
            .functions()
            .map(|data| {
                let name = data.name();
                let applications = &self.function_applications[name];
                let function = decode_function(data, applications, model)?;
                Ok((name.to_string(), function))
            })
            .collect()
    }
}

impl AllFixedPointsProperty {
    /// A property with the given templates, perturbation, and soft metadata (see the fields), for
    /// [`AllFixedPointsCegarExtension::new`].
    pub fn new(
        label: String,
        perturbation: Option<String>,
        counterexample_atoms: Vec<(TypedAst, (u32, u32))>,
        is_fixed_point: Bool,
        violates_property: Bool,
        soft: Option<(u32, BigRational)>,
    ) -> Self {
        AllFixedPointsProperty {
            label,
            perturbation,
            counterexample_atoms,
            is_fixed_point,
            violates_property,
            candidate_constants: Vec::new(),
            soft,
        }
    }

    /// The label for logging and reporting (the property name, with its perturbation if any).
    pub fn label(&self) -> &str {
        &self.label
    }

    /// `(priority_class, weight)` of a soft property; `None` if it is hard.
    pub fn soft(&self) -> Option<&(u32, BigRational)> {
        self.soft.as_ref()
    }

    /// The counterexample query `is_fixed_point & violates_property`.
    fn query(&self) -> Bool {
        Bool::and(&[&self.is_fixed_point, &self.violates_property])
    }

    /// Up to `limit` counterexamples of this property in the candidate given by the decoded
    /// `functions` and `model`, other than the `excluded` ones.
    fn find_counterexamples(
        &self,
        functions: &BTreeMap<String, IntFunction>,
        model: &Model,
        limit: usize,
        excluded: &[&Vec<u32>],
    ) -> anyhow::Result<Vec<Vec<u32>>> {
        let constants = self
            .candidate_constants
            .iter()
            .map(|constant| {
                let value = model
                    .eval(constant, true)
                    .expect("Correctness violation: Constant does not evaluate.");
                (constant.clone(), value)
            })
            .collect::<Vec<_>>();
        let query = specialize_formula(&self.query(), functions, &constants)?;

        let _quiet = QuietSegment::begin();
        let aux_solver = z3::Solver::new();
        aux_solver.assert(&query);
        for counterexample in excluded {
            aux_solver.assert(self.mk_equal_to(counterexample).not());
        }
        for (atom, (min, max)) in &self.counterexample_atoms {
            if let TypedAst::Int(atom) = atom {
                aux_solver.assert(atom.ge(Int::from_u64(u64::from(*min))));
                aux_solver.assert(atom.le(Int::from_u64(u64::from(*max))));
            }
        }

        // Search up to `limit` counterexample states.
        let mut counterexamples = Vec::new();
        while counterexamples.len() < limit {
            match aux_solver.check() {
                SatResult::Unsat => break,
                SatResult::Unknown => bail!(
                    "Z3 returned UNKNOWN when searching counterexamples of `{}`.",
                    self.label
                ),
                SatResult::Sat => {}
            }
            let aux_model = aux_solver
                .get_model()
                .expect("Model must exist when solver returns SAT.");

            let valuation = self
                .counterexample_atoms
                .iter()
                .map(|(atom, _)| {
                    atom.eval_as_constant(&aux_model)
                        .expect("Correctness violation: Atom does not evaluate.")
                })
                .collect::<Vec<_>>();

            aux_solver.assert(self.mk_equal_to(&valuation).not());
            counterexamples.push(valuation);
        }
        Ok(counterexamples)
    }

    /// The formula "`X` equals `valuation`".
    fn mk_equal_to(&self, valuation: &[u32]) -> Bool {
        let equalities = self
            .counterexample_atoms
            .iter()
            .zip(valuation)
            .map(|((atom, _), value)| {
                atom.eq(&atom.ast_type().new_value(*value))
                    .expect("Correctness violation: Atom and its value are incomparable.")
            })
            .collect::<Vec<_>>();
        Bool::and(&equalities)
    }

    /// The `template` with `X` replaced by `counterexample`, simplified.
    fn instantiate(&self, template: &Bool, counterexample: &[u32]) -> Bool {
        let values = self
            .counterexample_atoms
            .iter()
            .zip(counterexample)
            .map(|((atom, _), value)| {
                (
                    Dynamic::from(atom.clone()),
                    Dynamic::from(atom.ast_type().new_value(*value)),
                )
            })
            .collect::<Vec<_>>();
        let substitutions = values.iter().map(|(a, v)| (a, v)).collect::<Vec<_>>();
        template.substitute(&substitutions).simplify()
    }

    /// The lemma `!is_fixed_point(c)` for the counterexample `c` (the same for every property of
    /// a perturbation).
    fn mk_lemma(&self, counterexample: &[u32]) -> Bool {
        self.instantiate(&self.is_fixed_point, counterexample).not()
    }

    /// Whether `counterexample` (if it is a fixed point) violates this property. This only
    /// depends on the counterexample: `when` and `then` only compare its values to constants.
    fn is_violated_by(&self, counterexample: &[u32]) -> bool {
        self.instantiate(&self.violates_property, counterexample)
            .as_bool()
            .expect("Correctness violation: `violates_property` depends on more than `X`.")
    }
}

impl SolverExtension for AllFixedPointsCegarExtension {
    fn on_assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        collect_function_applications(formula, &mut self.function_applications);
        Ok(())
    }

    fn on_soft_assert(
        &mut self,
        formula: &Bool,
        _class: u32,
        _weight: &BigRational,
    ) -> anyhow::Result<()> {
        collect_function_applications(formula, &mut self.function_applications);
        Ok(())
    }

    /// The hard properties: one hard lemma per new (perturbation-specific) counterexample.
    fn post_check(&mut self, model: &Model) -> anyhow::Result<Vec<Bool>> {
        self.candidates_checked += 1;
        let new = self.refine(model, false)?;
        Ok(new.into_iter().map(|(lemma, _)| lemma).collect())
    }

    /// The soft properties: per new (perturbation-specific) counterexample, one soft lemma per
    /// priority class, weighted by the sum of the weights of the violated properties in that class.
    fn post_check_soft(&mut self, model: &Model) -> anyhow::Result<Vec<(Bool, u32, BigRational)>> {
        let mut lemmas = Vec::new();
        for (lemma, violated) in self.refine(model, true)? {
            // Found by a soft property, so it violates no hard one (see the module documentation).
            let costs = self
                .soft_costs(&violated)
                .expect("Correctness violation: A soft counterexample violates a hard property.");
            lemmas.extend(
                costs
                    .into_iter()
                    .map(|(class, weight)| (lemma.clone(), class, weight)),
            );
        }
        Ok(lemmas)
    }
}
