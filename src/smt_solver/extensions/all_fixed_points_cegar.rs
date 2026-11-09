//! CEGAR for `all_fixed_points` properties. Each property comes as templates over fresh
//! counterexample atoms `X`: `is_fixed_point(X)` and `violates_property(X)` (`when` holds,
//! `then` does not). Each round decodes the candidate network like the CLI, searches
//! `is_fixed_point(X) & violates_property(X)` in an auxiliary solver, and blocks every
//! counterexample `c` with the exact lemma `!is_fixed_point(c)`.
//!
//! Must run after lazy monotonicity (see `decode_candidate`); `ProblemEncoder::prepare` puts it
//! last.

use crate::smt_solver::utils::{
    FunctionApplications, IntFunction, Monotonicity, TypedAst, collect_function_applications,
    decode_point_function, extract_function_applications, specialize_formula,
};
use crate::smt_solver::{QuietSegment, SolverExtension};
use anyhow::bail;
use linked_hash_set::LinkedHashSet;
use log::info;
use num_rational::BigRational;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use z3::ast::{Ast, Bool, Dynamic, Int};
use z3::{FuncDecl, Model, SatResult};

/// The default maximum number of counterexamples found per property in one round.
pub const DEFAULT_MAX_CEX_PER_PROP_PER_ROUND: usize = 1000;

/// One `all_fixed_points` property: its formula templates (see the module documentation) and
/// the state the extension keeps for it.
///
/// The templates contain the uninterpreted update functions and perturbation symbols, which get
/// specialized to the candidate network in each round.
#[derive(Debug)]
pub struct AllFixedPointsProperty {
    /// A label for logging (the property name, with its perturbation if any).
    label: String,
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
    /// All counterexamples found so far (valuations of `X`).
    known_counterexamples: BTreeSet<Vec<u32>>,
}

/// A [`SolverExtension`] enforcing `all_fixed_points` properties by CEGAR (see the module
/// documentation). One instance holds all properties of a problem.
#[derive(Debug)]
pub struct AllFixedPointsCegarExtension {
    /// The uninterpreted update functions with their monotone arguments.
    ///
    // TODO: This is a temporary solution to copy the uninterpreted functions with their registered
    //       monotone arguments before this becomes tracked centrally.
    update_functions: Vec<(FuncDecl, BTreeMap<usize, Monotonicity>)>,
    /// The applications of `update_functions` in all assertions, hard and soft.
    ///
    // TODO: This is a temporary solution to copy the function applications before this becomes tracked centrally.
    // TODO: Under `IGNORED`, the CLI decoder skips soft assertions (`enforced_constraints`), so the
    //       decoded network can differ from this one at points only ignored soft constraints mention.
    function_applications: FunctionApplications,
    properties: Vec<AllFixedPointsProperty>,
    max_cex_per_prop_per_round: usize,
    /// The number of candidates checked so far (for logging).
    candidates_checked: usize,
}

impl AllFixedPointsCegarExtension {
    /// Create the extension for the given uninterpreted `update_functions` (with their
    /// monotone arguments) and `properties`.
    pub fn new(
        update_functions: Vec<(FuncDecl, BTreeMap<usize, Monotonicity>)>,
        properties: Vec<AllFixedPointsProperty>,
    ) -> Self {
        let function_names = update_functions
            .iter()
            .map(|(decl, _)| decl.name())
            .collect::<HashSet<_>>();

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
                            && !function_names.contains(&it.decl().name())
                    })
                    .collect();
                property
            })
            .collect();

        let function_applications = update_functions
            .iter()
            .map(|(decl, _)| (decl.name(), LinkedHashSet::new()))
            .collect();

        AllFixedPointsCegarExtension {
            update_functions,
            function_applications,
            properties,
            max_cex_per_prop_per_round: DEFAULT_MAX_CEX_PER_PROP_PER_ROUND,
            candidates_checked: 0,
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

    /// Decode the candidate network that this extension checks: one [`IntFunction`] per
    /// uninterpreted update function, keyed by its name. It agrees with the CLI decoder
    /// (`ProblemEncoder::decode_update_functions`) on every point, but skips its printing cleanup.
    ///
    /// **Assumption: `model` is monotone at the collected points**, otherwise the relaxation
    /// ([`IntFunction::relax_monotone_arguments`]) changes their values and known
    /// counterexamples can be found again (see `post_check`). Lazy monotonicity only ensures
    /// this in its own `post_check`, so this extension must run after it.
    pub fn decode_candidate(&self, model: &Model) -> anyhow::Result<BTreeMap<String, IntFunction>> {
        self.update_functions
            .iter()
            .map(|(decl, monotone_arguments)| {
                let name = decl.name();
                let applications = &self.function_applications[&name];
                let mut function = decode_point_function(decl, applications, model)?;
                function.relax_monotone_arguments(monotone_arguments);
                Ok((name, function))
            })
            .collect()
    }
}

impl AllFixedPointsProperty {
    /// A property with the given templates (see the fields), for
    /// [`AllFixedPointsCegarExtension::new`].
    pub fn new(
        label: String,
        counterexample_atoms: Vec<(TypedAst, (u32, u32))>,
        is_fixed_point: Bool,
        violates_property: Bool,
    ) -> Self {
        AllFixedPointsProperty {
            label,
            counterexample_atoms,
            is_fixed_point,
            violates_property,
            candidate_constants: Vec::new(),
            known_counterexamples: BTreeSet::new(),
        }
    }

    /// The counterexample query `is_fixed_point & violates_property`.
    fn query(&self) -> Bool {
        Bool::and(&[&self.is_fixed_point, &self.violates_property])
    }

    /// Up to `limit` counterexamples of this property in the candidate given by the decoded
    /// `functions` and `model`.
    fn find_counterexamples(
        &self,
        functions: &BTreeMap<String, IntFunction>,
        model: &Model,
        limit: usize,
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

    /// The lemma `!is_fixed_point(c)` for the counterexample `c`.
    fn mk_lemma(&self, counterexample: &[u32]) -> Bool {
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

        // Substitute the values into the `is_fixed_point` template.
        let substitutions = values.iter().map(|(a, v)| (a, v)).collect::<Vec<_>>();

        self.is_fixed_point
            .substitute(&substitutions)
            .simplify()
            .not()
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

    fn post_check(&mut self, model: &Model) -> anyhow::Result<Vec<Bool>> {
        self.candidates_checked += 1;
        let functions = self.decode_candidate(model)?;
        let mut lemmas = Vec::new();
        for property in &mut self.properties {
            let counterexamples = property.find_counterexamples(
                &functions,
                model,
                self.max_cex_per_prop_per_round,
            )?;
            if counterexamples.is_empty() {
                continue;
            }
            info!(
                "CEGAR round {}: `{}` has {} new counterexample(s).",
                self.candidates_checked,
                property.label,
                counterexamples.len()
            );
            for counterexample in counterexamples {
                // A known counterexample cannot be found again: its lemma `!is_fixed_point(c)` holds
                // in the model, and its points are collected, so the decoded network has the
                // model's values there. That relies on the decoding assumption (monotone points,
                // see `decode_candidate`); a lazy extension running after this one breaks it.
                lemmas.push(property.mk_lemma(&counterexample));
                let is_new = property.known_counterexamples.insert(counterexample);
                assert!(
                    is_new,
                    "Correctness violation: A known counterexample of `{}` was found again.",
                    property.label
                );
            }
        }
        Ok(lemmas)
    }
}
