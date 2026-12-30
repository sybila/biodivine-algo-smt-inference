//! Tests for trap space enumeration: [`crate::bn_inference::enumerate_maximal_trap_spaces`]
//! and [`crate::bn_inference::enumerate_minimal_trap_spaces`] (both backed by the shared
//! `trap_space_enumeration` module).
//!
//! The main tests compare the enumeration with an exhaustive oracle: for a small regulatory
//! graph, all Boolean networks are enumerated explicitly, each network's extremal trap spaces
//! inside the target are computed, and their union is taken. The helper tests for
//! `¬TrapSpace(X)` likewise compare the formula with exhaustive evaluation of the trap-space
//! condition.

use crate::bn_inference::constraints::{
    AllFixedPoints, CmpOp, ComparedValue, RegulatorIsMonotone, SoftConstraint, SpaceRelation,
    StateIsFixedPoint, ValueComparison, VariableInSpaceBinding,
};
use crate::bn_inference::integration_tests::{
    MONOTONICITY_ENCODINGS, problem_from_aeon, problem_from_aeon_with,
};
use crate::bn_inference::trap_space_enumeration::{
    mk_not_trap_space_formula, mk_not_trap_space_formula_with_cutoff,
};
use crate::bn_inference::{
    Encoder, InferenceProblem, MaximalTrapSpacesOptions, PerturbationEntry, PerturbationValue,
    PerturbedElement, ProblemEncoder, SpaceValue, TrapSpaceEnumerationOptions, TrapSpaceExtremum,
    enumerate_maximal_trap_spaces, enumerate_minimal_trap_spaces, enumerate_trap_spaces,
    for_each_maximal_trap_space, for_each_minimal_trap_space,
};
use crate::smt_solver::Monotonicity;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use crate::smt_solver::utils::extract_function_applications;
use biodivine_lib_param_bn::{BooleanNetwork, VariableId};
use num_rational::BigRational;
use num_traits::One;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use z3::ast::{Ast, Bool};

/// A tiny truth-table representation of a Boolean network with `n` variables.
/// `tables[var][input]` is the output of `f_var` at the input encoded in `input` (least
/// significant bit = first regulator). The regulator list of each variable is given by `arity`.
struct Oracle {
    variables: Vec<VariableId>,
    index: BTreeMap<VariableId, usize>,
    networks: Vec<Vec<Vec<bool>>>,
    regulators: Vec<Vec<usize>>,
    properties: Vec<AllFixedPoints>,
    perturbation: Option<BTreeMap<PerturbedElement, PerturbationEntry>>,
}

/// All truth tables for `arity` arguments, each as a vector of length `2^arity`.
fn all_tables(arity: usize) -> Vec<Vec<bool>> {
    let inputs = 1usize << arity;
    let count = 1usize << inputs;
    (0..count)
        .map(|table| (0..inputs).map(|input| (table >> input) & 1 == 1).collect())
        .collect()
}

/// The networks allowed by a problem: a fixed table for every fully specified update function
/// and every table satisfying the declared monotonicity constraints for uninterpreted ones. The
/// oracle ignores essentiality constraints (the tests that use it declare non-observable
/// regulations).
fn all_networks(
    problem: &InferenceProblem,
    variables: &[VariableId],
    regulators: &[Vec<usize>],
    monotone_arguments: &BTreeMap<usize, Vec<(usize, Monotonicity)>>,
) -> Vec<Vec<Vec<bool>>> {
    let mut networks = vec![Vec::new()];
    for (variable, variable_id) in variables.iter().enumerate() {
        let arity = regulators[variable].len();
        let mut tables = match problem[*variable_id].update_expression() {
            Some(expression) => {
                let arguments = problem[*variable_id].regulators_iter().collect::<Vec<_>>();
                let table = (0..(1usize << arity))
                    .map(|input| {
                        let values = arguments
                            .iter()
                            .enumerate()
                            .map(|(i, regulator)| (*regulator, (input >> i) & 1 == 1))
                            .collect::<HashMap<_, _>>();
                        expression
                            .evaluate(&values)
                            .expect("a fully specified update function is total")
                    })
                    .collect::<Vec<_>>();
                vec![table]
            }
            None => all_tables(arity),
        };
        tables.retain(|table| {
            monotone_arguments[&variable]
                .iter()
                .all(|(argument, monotonicity)| {
                    table_is_monotone(table, arity, *argument, *monotonicity)
                })
        });
        let mut extended = Vec::with_capacity(networks.len() * tables.len());
        for network in &networks {
            for table in &tables {
                let mut candidate = network.clone();
                candidate.push(table.clone());
                extended.push(candidate);
            }
        }
        networks = extended;
    }
    networks
}

/// Whether a truth table of `arity` arguments is monotone in `argument` with the given polarity.
fn table_is_monotone(
    table: &[bool],
    arity: usize,
    argument: usize,
    monotonicity: Monotonicity,
) -> bool {
    for input in 0..(1usize << arity) {
        if (input >> argument) & 1 != 0 {
            continue;
        }
        let low = table[input];
        let high = table[input | (1usize << argument)];
        match monotonicity {
            Monotonicity::Positive if low && !high => return false,
            Monotonicity::Negative if high && !low => return false,
            _ => {}
        }
    }
    true
}

/// Is `sub` a subspace of `sup`?
fn is_subspace(sub: &[SpaceValue], sup: &[SpaceValue]) -> bool {
    sub.iter().zip(sup).all(|(a, b)| {
        matches!(
            (a, b),
            (SpaceValue::Any, SpaceValue::Any)
                | (SpaceValue::Zero, SpaceValue::Zero)
                | (SpaceValue::Zero, SpaceValue::Any)
                | (SpaceValue::One, SpaceValue::One)
                | (SpaceValue::One, SpaceValue::Any)
        )
    })
}

/// Are `left` and `right` disjoint (no state belongs to both)?
fn is_disjoint(left: &[SpaceValue], right: &[SpaceValue]) -> bool {
    left.iter().zip(right).any(|(a, b)| {
        matches!(
            (a, b),
            (SpaceValue::Zero, SpaceValue::One) | (SpaceValue::One, SpaceValue::Zero)
        )
    })
}

/// Does the set contain two distinct spaces where one is a subspace of the other?
fn has_nested_pair(spaces: &BTreeSet<Vec<SpaceValue>>) -> bool {
    spaces.iter().any(|small| {
        spaces
            .iter()
            .any(|large| small != large && is_subspace(small, large))
    })
}

impl Oracle {
    fn new(problem: &InferenceProblem) -> Self {
        Self::new_with(problem, None)
    }

    /// Oracle for trap spaces of the network perturbed by the named concrete fixed perturbation.
    fn new_perturbed(problem: &InferenceProblem, perturbation: &str) -> Self {
        Self::new_with(problem, Some(perturbation))
    }

    fn new_with(problem: &InferenceProblem, perturbation: Option<&str>) -> Self {
        let variables = problem.variables().collect::<Vec<_>>();
        let index = variables
            .iter()
            .enumerate()
            .map(|(i, variable)| (*variable, i))
            .collect::<BTreeMap<_, _>>();
        let regulators = variables
            .iter()
            .map(|variable| {
                problem[*variable]
                    .regulators_iter()
                    .map(|regulator| index[&regulator])
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let monotone_arguments = variables
            .iter()
            .enumerate()
            .map(|(variable, data)| {
                let arguments = problem
                    .constraints()
                    .filter_map(|(constraint, _)| constraint.downcast_ref::<RegulatorIsMonotone>())
                    .filter(|constraint| constraint.target() == *data)
                    .filter_map(|constraint| {
                        constraint
                            .argument_index(problem)
                            .map(|argument| (argument, constraint.monotonicity()))
                    })
                    .collect::<Vec<_>>();
                (variable, arguments)
            })
            .collect::<BTreeMap<_, _>>();
        let networks = all_networks(problem, &variables, &regulators, &monotone_arguments);
        let properties = problem
            .constraints()
            .filter_map(|(constraint, _)| constraint.downcast_ref::<AllFixedPoints>().cloned())
            .collect();
        let perturbation = perturbation.map(|name| {
            problem
                .get_perturbation(name)
                .expect("the oracle only uses declared perturbations")
                .clone()
        });
        Oracle {
            variables,
            index,
            networks,
            regulators,
            properties,
            perturbation,
        }
    }

    /// The value of variable `variable` at `input` in `network`, after applying the perturbation
    /// (if any). The wild-type table is indexed by the full input vector over the regulators; a
    /// perturbed regulation replaces its input bit, and a perturbed variable output ignores the
    /// input entirely.
    fn effective_output(&self, variable: usize, input: usize, network: &[Vec<bool>]) -> bool {
        let Some(entries) = &self.perturbation else {
            return network[variable][input];
        };
        let target = self.variables[variable];
        if let Some(entry) = entries.get(&PerturbedElement::Variable(target)) {
            return match entry.value {
                PerturbationValue::Fixed(value) => value != 0,
                PerturbationValue::Inferred => {
                    panic!("the oracle only supports concrete fixed perturbations")
                }
            };
        }
        let mut wild_input = input;
        for (i, regulator) in self.regulators[variable].iter().enumerate() {
            let element = PerturbedElement::Regulation {
                regulator: self.variables[*regulator],
                target,
            };
            let Some(entry) = entries.get(&element) else {
                continue;
            };
            let bit = match entry.value {
                PerturbationValue::Fixed(value) => value != 0,
                PerturbationValue::Inferred => {
                    panic!("the oracle only supports concrete fixed perturbations")
                }
            };
            if bit {
                wild_input |= 1usize << i;
            } else {
                wild_input &= !(1usize << i);
            }
        }
        network[variable][wild_input]
    }

    fn allows(value: SpaceValue, bit: bool) -> bool {
        match value {
            SpaceValue::Zero => !bit,
            SpaceValue::One => bit,
            SpaceValue::Any => true,
        }
    }

    /// Check that `space` is a trap space of `network`.
    fn is_trap(&self, space: &[SpaceValue], network: &[Vec<bool>]) -> bool {
        for variable in 0..self.regulators.len() {
            let regs = &self.regulators[variable];
            let inputs = 1usize << regs.len();
            for input in 0..inputs {
                // Skip inputs that are outside the space.
                let inside = regs
                    .iter()
                    .enumerate()
                    .all(|(i, regulator)| Self::allows(space[*regulator], (input >> i) & 1 == 1));
                if !inside {
                    continue;
                }
                if !Self::allows(
                    space[variable],
                    self.effective_output(variable, input, network),
                ) {
                    return false;
                }
            }
        }
        true
    }

    fn operand_value(&self, operand: &ComparedValue, state: &[bool]) -> u32 {
        match operand {
            ComparedValue::Constant(value) => *value,
            ComparedValue::VariableInState(_, variable) => u32::from(state[self.index[variable]]),
            ComparedValue::UpdateFunctionOutputInState(..) => {
                unreachable!("`all_fixed_points` operands are read as values")
            }
        }
    }

    fn comparison_holds(&self, comparison: &ValueComparison, state: &[bool]) -> bool {
        let left = self.operand_value(&comparison.left, state);
        let right = self.operand_value(&comparison.right, state);
        match comparison.op {
            CmpOp::Less => left < right,
            CmpOp::LessEqual => left <= right,
            CmpOp::Equal => left == right,
            CmpOp::NotEqual => left != right,
            CmpOp::GreaterEqual => left >= right,
            CmpOp::Greater => left > right,
        }
    }

    /// Does `network` satisfy all hard `all_fixed_points` properties of the problem?
    fn satisfies_properties(&self, network: &[Vec<bool>]) -> bool {
        let n = self.variables.len();
        for state_bits in 0..(1usize << n) {
            let state = (0..n)
                .map(|i| (state_bits >> i) & 1 == 1)
                .collect::<Vec<_>>();
            let fixed_point = self.regulators.iter().enumerate().all(|(variable, regs)| {
                let input = regs
                    .iter()
                    .enumerate()
                    .fold(0usize, |input, (i, regulator)| {
                        input | (usize::from(state[*regulator]) << i)
                    });
                network[variable][input] == state[variable]
            });
            if !fixed_point {
                continue;
            }
            for property in &self.properties {
                let when_holds = property
                    .when()
                    .iter()
                    .all(|c| self.comparison_holds(c, &state));
                let then_holds = property
                    .then()
                    .iter()
                    .all(|c| self.comparison_holds(c, &state));
                if when_holds && !then_holds {
                    return false;
                }
            }
        }
        true
    }

    /// The union of the maximal trap spaces of every valid network that satisfy the position
    /// constraints `M ⊆ target` (when `target` is given) and `M ∩ avoid = ∅` (when `avoid` is
    /// given).
    ///
    /// Maximality is assessed among the constraint-satisfying trap spaces of each network
    /// (semantics A), so all spaces over the variables are examined and filtered by the
    /// constraints before taking the inclusion-maximal trap spaces.
    fn maximal_trap_spaces(
        &self,
        target: Option<&[SpaceValue]>,
        avoid: Option<&[SpaceValue]>,
    ) -> BTreeSet<Vec<SpaceValue>> {
        let all_spaces = Self::all_spaces(self.variables.len());
        let spaces = all_spaces
            .iter()
            .filter(|space| target.is_none_or(|target| is_subspace(space, target)))
            .filter(|space| avoid.is_none_or(|avoid| is_disjoint(space, avoid)))
            .collect::<Vec<_>>();
        let mut result = BTreeSet::new();
        for network in &self.networks {
            if !self.satisfies_properties(network) {
                continue;
            }
            let traps = spaces
                .iter()
                .copied()
                .filter(|space| self.is_trap(space, network))
                .collect::<Vec<_>>();
            for space in &traps {
                let maximal = !traps
                    .iter()
                    .any(|other| *space != *other && is_subspace(space, other));
                if maximal {
                    result.insert((*space).clone());
                }
            }
        }
        result
    }

    /// The dual of [`Self::maximal_trap_spaces`]: the union of the inclusion-minimal
    /// constraint-satisfying trap spaces of every valid network.
    fn minimal_trap_spaces(
        &self,
        target: Option<&[SpaceValue]>,
        avoid: Option<&[SpaceValue]>,
    ) -> BTreeSet<Vec<SpaceValue>> {
        let all_spaces = Self::all_spaces(self.variables.len());
        let spaces = all_spaces
            .iter()
            .filter(|space| target.is_none_or(|target| is_subspace(space, target)))
            .filter(|space| avoid.is_none_or(|avoid| is_disjoint(space, avoid)))
            .collect::<Vec<_>>();
        let mut result = BTreeSet::new();
        for network in &self.networks {
            if !self.satisfies_properties(network) {
                continue;
            }
            let traps = spaces
                .iter()
                .copied()
                .filter(|space| self.is_trap(space, network))
                .collect::<Vec<_>>();
            for space in &traps {
                let minimal = !traps
                    .iter()
                    .any(|other| *space != *other && is_subspace(other, space));
                if minimal {
                    result.insert((*space).clone());
                }
            }
        }
        result
    }

    /// All spaces of `variable_count` variables, as vectors of per-variable values.
    fn all_spaces(variable_count: usize) -> Vec<Vec<SpaceValue>> {
        let mut spaces = vec![Vec::new()];
        for _ in 0..variable_count {
            let mut extended = Vec::new();
            for space in &spaces {
                for choice in [SpaceValue::Zero, SpaceValue::One, SpaceValue::Any] {
                    let mut candidate = space.clone();
                    candidate.push(choice);
                    extended.push(candidate);
                }
            }
            spaces = extended;
        }
        spaces
    }
}

/// Resolve `values` (given by variable name) to a target vector in `problem.variables()` order.
fn resolve_target(problem: &InferenceProblem, values: &[(&str, SpaceValue)]) -> Vec<SpaceValue> {
    let named = values
        .iter()
        .map(|(name, value)| {
            let variable = problem
                .find_variable(name)
                .unwrap_or_else(|| panic!("Unknown variable `{name}`."));
            (variable, *value)
        })
        .collect::<BTreeMap<_, _>>();
    problem
        .variables()
        .map(|variable| named[&variable])
        .collect()
}

fn target_map(
    problem: &InferenceProblem,
    target: &[SpaceValue],
) -> BTreeMap<VariableId, SpaceValue> {
    problem.variables().zip(target.iter().copied()).collect()
}

fn result_set(
    problem: &InferenceProblem,
    result: &[BTreeMap<VariableId, SpaceValue>],
) -> BTreeSet<Vec<SpaceValue>> {
    result
        .iter()
        .map(|space| {
            problem
                .variables()
                .map(|variable| space[&variable])
                .collect::<Vec<_>>()
        })
        .collect()
}

/// Declare the enumerated space `M` in `problem` and, when given, the `target` and `avoid`
/// spaces with the position constraints `M ⊆ target` and `M ∩ avoid = ∅`.
fn declare_space_constraints(
    problem: &mut InferenceProblem,
    target: Option<&[SpaceValue]>,
    avoid: Option<&[SpaceValue]>,
) -> Result<(), anyhow::Error> {
    let variables = problem.variables().collect::<Vec<_>>();
    problem.declare_space("M")?;
    for (name, values) in [("target", target), ("avoid", avoid)] {
        let Some(values) = values else {
            continue;
        };
        assert_eq!(
            values.len(),
            variables.len(),
            "the constraint space must assign every variable"
        );
        problem.declare_space(name)?;
        for (variable, value) in variables.iter().zip(values) {
            problem.assert_constraint(VariableInSpaceBinding::new(
                name,
                *variable,
                BTreeSet::from([*value]),
            ))?;
        }
    }
    if target.is_some() {
        problem.assert_constraint(SpaceRelation::subspace("M", "target"))?;
    }
    if avoid.is_some() {
        problem.assert_constraint(SpaceRelation::disjoint("M", "avoid"))?;
    }
    Ok(())
}

/// Check the enumeration against the exhaustive oracle for every monotonicity encoding, with
/// optional position constraints `M ⊆ target` and `M ∩ avoid = ∅`, and return the expected set.
fn check_constraints(
    aeon: &str,
    target: Option<&[(&str, SpaceValue)]>,
    avoid: Option<&[(&str, SpaceValue)]>,
    perturbation: Option<&str>,
    require_non_empty: bool,
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    let oracle_problem = problem_from_aeon(aeon)?;
    let target_values = target.map(|it| resolve_target(&oracle_problem, it));
    let avoid_values = avoid.map(|it| resolve_target(&oracle_problem, it));
    let oracle = match perturbation {
        Some(perturbation) => Oracle::new_perturbed(&oracle_problem, perturbation),
        None => Oracle::new(&oracle_problem),
    };
    let expected = oracle.maximal_trap_spaces(target_values.as_deref(), avoid_values.as_deref());
    assert!(
        !require_non_empty || !expected.is_empty(),
        "the oracle must find at least one maximal trap space"
    );

    for encoding in MONOTONICITY_ENCODINGS {
        let mut problem = problem_from_aeon(aeon)?;
        declare_space_constraints(
            &mut problem,
            target_values.as_deref(),
            avoid_values.as_deref(),
        )?;
        let result = enumerate_maximal_trap_spaces(
            problem,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                perturbation: perturbation.map(str::to_string),
                ..Default::default()
            },
        )?;
        let problem = problem_from_aeon(aeon)?;
        let actual = result_set(&problem, &result);
        assert_eq!(
            actual, expected,
            "encoding `{encoding:?}`, target={target:?}, avoid={avoid:?}, perturbation={perturbation:?}"
        );
        assert_eq!(
            result.len(),
            actual.len(),
            "duplicate spaces for encoding `{encoding:?}`"
        );
    }
    Ok(expected)
}

/// Check `enumerate_maximal_trap_spaces` against the exhaustive oracle for every monotonicity
/// encoding with the constraint `M ⊆ target`, and return the expected set.
fn check_target(
    aeon: &str,
    target: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_constraints(aeon, Some(target), None, None, true)
}

/// Check the unconstrained case (no user constraint on `M`) against the exhaustive oracle.
fn check_unconstrained(aeon: &str) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_constraints(aeon, None, None, None, true)
}

/// Check both position constraints `M ⊆ target` and `M ∩ avoid = ∅` against the oracle.
fn check_target_with_avoid(
    aeon: &str,
    target: &[(&str, SpaceValue)],
    avoid: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_constraints(aeon, Some(target), Some(avoid), None, true)
}

/// Assert that `expected` is not just the target itself, so an oracle test cannot be vacuous.
fn assert_nontrivial_expected(
    aeon: &str,
    target: &[(&str, SpaceValue)],
    expected: &BTreeSet<Vec<SpaceValue>>,
) -> Result<(), anyhow::Error> {
    let problem = problem_from_aeon(aeon)?;
    let target_vector = resolve_target(&problem, target);
    assert_ne!(
        expected,
        &BTreeSet::from([target_vector]),
        "expected set must not be just the target ({aeon:?}, {target:?})"
    );
    Ok(())
}

/// Check a monotone target against the oracle and assert both that the expectation is not just
/// the target and that removing the monotonicity declarations changes the expected result.
fn check_target_changes_with_monotonicity(
    monotone_aeon: &str,
    unconstrained_aeon: &str,
    target: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    let expected = check_target(monotone_aeon, target)?;
    assert_nontrivial_expected(monotone_aeon, target, &expected)?;
    let unconstrained_problem = problem_from_aeon(unconstrained_aeon)?;
    let target_vector = resolve_target(&unconstrained_problem, target);
    let unconstrained =
        Oracle::new(&unconstrained_problem).maximal_trap_spaces(Some(&target_vector), None);
    assert_ne!(
        expected, unconstrained,
        "declaring monotonicity must change the expected result ({monotone_aeon:?}, {target:?})"
    );
    Ok(expected)
}

/// Check a named concrete fixed perturbation with the constraint `M ⊆ target` against the
/// exhaustive oracle for every monotonicity encoding and return the expected set.
fn check_perturbed_target(
    aeon: &str,
    perturbation: &str,
    target: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_constraints(aeon, Some(target), None, Some(perturbation), true)
}

/// Same as [`check_perturbed_target`], but allows the oracle to find no trap space (e.g. a
/// target inconsistent with the perturbation).
fn check_perturbed_target_allowing_empty(
    aeon: &str,
    perturbation: &str,
    target: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_constraints(aeon, Some(target), None, Some(perturbation), false)
}

/// Minimal-trap-space analogue of [`check_constraints`]: check
/// `enumerate_minimal_trap_spaces` (with `extremum` forced, even though the options passed
/// carry the maximal default) against the exhaustive oracle for every monotonicity encoding.
fn check_minimal_constraints(
    aeon: &str,
    target: Option<&[(&str, SpaceValue)]>,
    avoid: Option<&[(&str, SpaceValue)]>,
    perturbation: Option<&str>,
    require_non_empty: bool,
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    let oracle_problem = problem_from_aeon(aeon)?;
    let target_values = target.map(|it| resolve_target(&oracle_problem, it));
    let avoid_values = avoid.map(|it| resolve_target(&oracle_problem, it));
    let oracle = match perturbation {
        Some(perturbation) => Oracle::new_perturbed(&oracle_problem, perturbation),
        None => Oracle::new(&oracle_problem),
    };
    let expected = oracle.minimal_trap_spaces(target_values.as_deref(), avoid_values.as_deref());
    assert!(
        !require_non_empty || !expected.is_empty(),
        "the oracle must find at least one minimal trap space"
    );

    for encoding in MONOTONICITY_ENCODINGS {
        let mut problem = problem_from_aeon(aeon)?;
        declare_space_constraints(
            &mut problem,
            target_values.as_deref(),
            avoid_values.as_deref(),
        )?;
        let options = TrapSpaceEnumerationOptions {
            encoding,
            perturbation: perturbation.map(str::to_string),
            // Deliberately left at the Maximal default: the wrapper must force Minimal.
            ..Default::default()
        };
        let result = enumerate_minimal_trap_spaces(problem, "M", &options)?;
        let problem = problem_from_aeon(aeon)?;
        let actual = result_set(&problem, &result);
        assert_eq!(
            actual, expected,
            "encoding `{encoding:?}`, target={target:?}, avoid={avoid:?}, perturbation={perturbation:?}"
        );
        assert_eq!(
            result.len(),
            actual.len(),
            "duplicate spaces for encoding `{encoding:?}`"
        );
    }
    Ok(expected)
}

fn check_minimal_target(
    aeon: &str,
    target: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_minimal_constraints(aeon, Some(target), None, None, true)
}

fn check_minimal_unconstrained(aeon: &str) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_minimal_constraints(aeon, None, None, None, true)
}

fn check_minimal_target_with_avoid(
    aeon: &str,
    target: &[(&str, SpaceValue)],
    avoid: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_minimal_constraints(aeon, Some(target), Some(avoid), None, true)
}

fn check_minimal_perturbed_target(
    aeon: &str,
    perturbation: &str,
    target: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_minimal_constraints(aeon, Some(target), None, Some(perturbation), true)
}

/// All assignments of the variables to `{0, 1, *}`.
fn all_assignments(variables: &[VariableId]) -> Vec<BTreeMap<VariableId, SpaceValue>> {
    let mut assignments = vec![BTreeMap::new()];
    for variable in variables {
        let mut extended = Vec::new();
        for assignment in &assignments {
            for value in [SpaceValue::Zero, SpaceValue::One, SpaceValue::Any] {
                let mut candidate = assignment.clone();
                candidate.insert(*variable, value);
                extended.push(candidate);
            }
        }
        assignments = extended;
    }
    assignments
}

/// Expected value of `TrapSpace(X)` by exhaustive evaluation of the truth tables.
fn expected_is_trap_space(
    regulator_map: &BTreeMap<VariableId, Vec<VariableId>>,
    tables: &BTreeMap<VariableId, Vec<bool>>,
    assignment: &BTreeMap<VariableId, SpaceValue>,
) -> bool {
    for (variable, regulators) in regulator_map {
        let required = match assignment[variable] {
            SpaceValue::Zero => false,
            SpaceValue::One => true,
            SpaceValue::Any => continue,
        };
        for (input, output) in tables[variable].iter().enumerate() {
            let inside = regulators.iter().enumerate().all(|(i, regulator)| {
                let bit = (input >> i) & 1 == 1;
                match assignment[regulator] {
                    SpaceValue::Zero => !bit,
                    SpaceValue::One => bit,
                    SpaceValue::Any => true,
                }
            });
            if inside && *output != required {
                return false;
            }
        }
    }
    true
}

/// Pin `tables` as the interpretations of the update functions in `solver`.
fn pin_network(
    solver: &z3::Solver,
    encoder: &ProblemEncoder,
    regulator_map: &BTreeMap<VariableId, Vec<VariableId>>,
    tables: &BTreeMap<VariableId, Vec<bool>>,
) {
    for (variable, regulators) in regulator_map {
        for (input, output) in tables[variable].iter().enumerate() {
            let args = (0..regulators.len())
                .map(|i| Bool::from_bool((input >> i) & 1 == 1))
                .collect::<Vec<_>>();
            let args = args.into_iter().map(Into::into).collect::<Vec<_>>();
            let call = encoder
                .mk_update_function_call(*variable, &args)
                .as_bool()
                .expect("tests only use Boolean models")
                .clone();
            solver.assert(call.iff(Bool::from_bool(*output)));
        }
    }
}

/// The effective (perturbed) truth tables of the network under `perturbation`, if any.
fn effective_tables(
    problem: &InferenceProblem,
    tables: &BTreeMap<VariableId, Vec<bool>>,
    perturbation: Option<&str>,
) -> BTreeMap<VariableId, Vec<bool>> {
    let Some(name) = perturbation else {
        return tables.clone();
    };
    let entries = problem
        .get_perturbation(name)
        .expect("the test only uses declared perturbations");
    let mut result = BTreeMap::new();
    for variable in problem.variables() {
        let regulators = problem[variable].regulators_iter().collect::<Vec<_>>();
        let wild = &tables[&variable];
        if let Some(entry) = entries.get(&PerturbedElement::Variable(variable)) {
            let value = match entry.value {
                PerturbationValue::Fixed(value) => value != 0,
                PerturbationValue::Inferred => {
                    panic!("the test only uses concrete fixed perturbations")
                }
            };
            result.insert(variable, vec![value; wild.len()]);
            continue;
        }
        let mut table = vec![false; wild.len()];
        for (input, output) in table.iter_mut().enumerate() {
            let mut wild_input = input;
            for (i, regulator) in regulators.iter().enumerate() {
                let element = PerturbedElement::Regulation {
                    regulator: *regulator,
                    target: variable,
                };
                let Some(entry) = entries.get(&element) else {
                    continue;
                };
                let bit = match entry.value {
                    PerturbationValue::Fixed(value) => value != 0,
                    PerturbationValue::Inferred => {
                        panic!("the test only uses concrete fixed perturbations")
                    }
                };
                if bit {
                    wild_input |= 1usize << i;
                } else {
                    wild_input &= !(1usize << i);
                }
            }
            *output = wild[wild_input];
        }
        result.insert(variable, table);
    }
    result
}

/// Check [`mk_not_trap_space_formula`] against exhaustive evaluation for every assignment of
/// the variables to `{0, 1, *}`. The `tables` always describe the wild-type network; when a
/// `perturbation` is given, the formula and the expected trap-space condition both use the
/// effective perturbed network.
fn check_not_trap_formula(
    problem: InferenceProblem,
    tables: &BTreeMap<VariableId, Vec<bool>>,
    fully_specified: bool,
    perturbation: Option<&str>,
) -> Result<(), anyhow::Error> {
    let variables = problem.variables().collect::<Vec<_>>();
    let regulator_map = variables
        .iter()
        .map(|variable| {
            (
                *variable,
                problem[*variable].regulators_iter().collect::<Vec<_>>(),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let encoder = ProblemEncoder::prepare(
        problem,
        true,
        crate::smt_solver::extensions::monotonicity::MonotonicityEncoding::InstantiatedEager,
        true,
        crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY,
    )?;
    for variable in &variables {
        let is_fully_specified = encoder
            .update_function(*variable)
            .as_fully_specified()
            .is_some();
        assert_eq!(
            is_fully_specified, fully_specified,
            "unexpected update function kind for `{}`",
            encoder.problem[*variable].name
        );
    }
    let expected_tables = effective_tables(&encoder.problem, tables, perturbation);
    let perturbation_encoder = perturbation.map(|name| encoder.perturbation_encoder(name));
    let trap_encoder: &dyn Encoder = match &perturbation_encoder {
        Some(encoder) => encoder,
        None => &encoder,
    };

    for assignment in all_assignments(&variables) {
        let formulas = [
            (
                "default",
                mk_not_trap_space_formula(trap_encoder, &assignment),
            ),
            (
                "cutoff-0",
                mk_not_trap_space_formula_with_cutoff(trap_encoder, &assignment, 0),
            ),
            (
                "expanded",
                mk_not_trap_space_formula_with_cutoff(trap_encoder, &assignment, 2),
            ),
        ];
        for (mode, formula) in formulas {
            let solver = z3::Solver::new();
            pin_network(&solver, &encoder, &regulator_map, tables);
            solver.assert(&formula);
            let result = solver.check();
            assert!(
                matches!(result, z3::SatResult::Sat | z3::SatResult::Unsat),
                "the query must be decided, got {result:?}"
            );
            let formula_says_not_trap = matches!(result, z3::SatResult::Sat);
            let expected_not_trap =
                !expected_is_trap_space(&regulator_map, &expected_tables, &assignment);
            assert_eq!(
                formula_says_not_trap, expected_not_trap,
                "assignment {assignment:?} (fully_specified={fully_specified}, perturbation={perturbation:?}, mode={mode})"
            );
        }
    }
    Ok(())
}

/// Build the truth tables of a fully specified network in the regulator order of `problem`.
fn fully_specified_tables(
    aeon: &str,
    problem: &InferenceProblem,
) -> Result<BTreeMap<VariableId, Vec<bool>>, anyhow::Error> {
    let network = BooleanNetwork::try_from(aeon).map_err(anyhow::Error::msg)?;
    let mut tables = BTreeMap::new();
    for variable in problem.variables() {
        let regulators = problem[variable].regulators_iter().collect::<Vec<_>>();
        let function = network
            .get_update_function(variable)
            .as_ref()
            .ok_or_else(|| anyhow::anyhow!("expected a fully specified update function"))?;
        let mut table = Vec::new();
        for input in 0..(1usize << regulators.len()) {
            let values = regulators
                .iter()
                .enumerate()
                .map(|(i, regulator)| (*regulator, (input >> i) & 1 == 1))
                .collect::<HashMap<_, _>>();
            let output = function
                .evaluate(&values)
                .ok_or_else(|| anyhow::anyhow!("update function is not total"))?;
            table.push(output);
        }
        tables.insert(variable, table);
    }
    Ok(tables)
}

/// The `¬TrapSpace(X)` helper agrees with exhaustive evaluation of
/// `∀ input ∈ X: f(input) ∈ X` for a small uninterpreted network: `a` has arity 0, `b` arity 1,
/// `c` arity 2, and all 27 assignments of `{0, 1, *}` are checked (including fixed outputs and
/// mixed fixed/`*` inputs).
#[test]
fn not_trap_formula_matches_uninterpreted_network() -> Result<(), anyhow::Error> {
    let aeon = "a -?? b\na -?? c\nb -?? c\n";
    let graph_problem = problem_from_aeon(aeon)?;
    let tables = [
        ("a", vec![true]),
        ("b", vec![false, true]),
        ("c", vec![false, true, true, false]),
    ]
    .into_iter()
    .map(|(name, table)| {
        (
            graph_problem
                .find_variable(name)
                .expect("the test variable exists"),
            table,
        )
    })
    .collect::<BTreeMap<_, _>>();
    let problem = problem_from_aeon(aeon)?;
    check_not_trap_formula(problem, &tables, false, None)
}

/// The `¬TrapSpace(X)` helper agrees with exhaustive evaluation for a small fully specified
/// network (again covering arity 0, fixed outputs, and mixed fixed/`*` inputs).
#[test]
fn not_trap_formula_matches_fully_specified_network() -> Result<(), anyhow::Error> {
    let aeon = "a -?? b\na -?? c\nb -?? c\n$a: 1\n$b: !a\n$c: (a & b)\n";
    let problem = problem_from_aeon(aeon)?;
    let tables = fully_specified_tables(aeon, &problem)?;
    check_not_trap_formula(problem, &tables, true, None)
}

/// The `¬TrapSpace(X)` helper agrees with exhaustive evaluation when arguments are declared
/// monotone (positive, negative, and a mix with a non-monotone argument). This exercises the
/// extreme-point expansion: only the worst-case extreme point of each monotone argument is
/// checked, while non-monotone arguments are still enumerated.
#[test]
fn not_trap_formula_matches_monotone_uninterpreted_network() -> Result<(), anyhow::Error> {
    let tables_for = |problem: &InferenceProblem, tables: &[(&str, Vec<bool>)]| {
        tables
            .iter()
            .map(|(name, table)| {
                (
                    problem
                        .find_variable(name)
                        .expect("the test variable exists"),
                    table.clone(),
                )
            })
            .collect::<BTreeMap<_, _>>()
    };

    // Positive monotonicity.
    let aeon = "a -?? b\nb ->? c\n";
    let graph = problem_from_aeon(aeon)?;
    let tables = tables_for(
        &graph,
        &[
            ("a", vec![true]),
            ("b", vec![false, true]),
            ("c", vec![false, true]),
        ],
    );
    check_not_trap_formula(problem_from_aeon(aeon)?, &tables, false, None)?;

    // Negative monotonicity.
    let aeon = "a -?? b\nb -|? c\n";
    let graph = problem_from_aeon(aeon)?;
    let tables = tables_for(
        &graph,
        &[
            ("a", vec![true]),
            ("b", vec![false, true]),
            ("c", vec![true, false]),
        ],
    );
    check_not_trap_formula(problem_from_aeon(aeon)?, &tables, false, None)?;

    // `c` is positive in both regulators; `b` has an unknown (non-monotone) regulator.
    let aeon = "a -?? b\na ->? c\nb ->? c\n";
    let graph = problem_from_aeon(aeon)?;
    let tables = tables_for(
        &graph,
        &[
            ("a", vec![true]),
            ("b", vec![false, true]),
            ("c", vec![false, false, false, true]),
        ],
    );
    check_not_trap_formula(problem_from_aeon(aeon)?, &tables, false, None)
}

/// The same check for fully specified functions with declared monotonicity, including a
/// perturbed context.
#[test]
fn not_trap_formula_matches_monotone_fully_specified_network() -> Result<(), anyhow::Error> {
    let aeon = "a -?? b\na ->? c\nb ->? c\n$a: 1\n$b: a\n$c: (a & b)\n";
    let problem = problem_from_aeon(aeon)?;
    let tables = fully_specified_tables(aeon, &problem)?;
    check_not_trap_formula(problem, &tables, true, None)?;

    // A concrete fixed regulation perturbation keeps the monotonicity of `c` in its remaining
    // argument; the monotone extreme-point expansion must also apply under the perturbation.
    let perturbed = "a -?? b\na ->? c\nb ->? c\n$a: 1\n$b: a\n$c: (a & b)\n\
                     #! perturbation : declare : p\n\
                     #! perturbation : p : must : regulation : a : c : 0\n";
    let problem = problem_from_aeon(perturbed)?;
    let tables = fully_specified_tables(perturbed, &problem)?;
    check_not_trap_formula(problem, &tables, true, Some("p"))
}

/// Under a concrete fixed variable perturbation and a regulation perturbation, `¬TrapSpace(X)`
/// agrees with exhaustive evaluation of the perturbed network: the perturbed output ignores its
/// inputs and the perturbed regulation argument is replaced by its value.
#[test]
fn perturbed_not_trap_formula_matches_uninterpreted_network() -> Result<(), anyhow::Error> {
    let aeon = "a -?? b\na -?? c\nb -?? c\n\
                #! perturbation : declare : p\n\
                #! perturbation : p : must : variable : a : 1\n\
                #! perturbation : p : must : regulation : a : c : 0\n";
    let graph_problem = problem_from_aeon(aeon)?;
    let tables = [
        ("a", vec![true]),
        ("b", vec![false, true]),
        ("c", vec![false, true, true, false]),
    ]
    .into_iter()
    .map(|(name, table)| {
        (
            graph_problem
                .find_variable(name)
                .expect("the test variable exists"),
            table,
        )
    })
    .collect::<BTreeMap<_, _>>();
    let problem = problem_from_aeon(aeon)?;
    check_not_trap_formula(problem, &tables, false, Some("p"))
}

/// The same check for a fully specified network with a variable knockout and a regulation
/// perturbation.
#[test]
fn perturbed_not_trap_formula_matches_fully_specified_network() -> Result<(), anyhow::Error> {
    let aeon = "a -?? b\na -?? c\nb -?? c\n$a: 1\n$b: !a\n$c: (a & b)\n\
                #! perturbation : declare : p\n\
                #! perturbation : p : must : variable : a : 0\n\
                #! perturbation : p : must : regulation : b : c : 1\n";
    let problem = problem_from_aeon(aeon)?;
    let tables = fully_specified_tables(aeon, &problem)?;
    check_not_trap_formula(problem, &tables, true, Some("p"))
}

/// The `¬TrapSpace(X)` helper actually takes the worst-case extreme-point path when
/// monotonicity is declared: one application at the maximum for required `0` (or minimum for
/// required `1`), instead of all `2^k` box points. Without declared monotonicity the box is still
/// enumerated concretely.
#[test]
fn not_trap_formula_uses_worst_case_extreme_point() -> Result<(), anyhow::Error> {
    let make_formula = |aeon: &str, required: SpaceValue| -> Result<Bool, anyhow::Error> {
        let problem = problem_from_aeon(aeon)?;
        let encoder = ProblemEncoder::prepare(
            problem,
            true,
            MonotonicityEncoding::InstantiatedEager,
            true,
            crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY,
        )?;
        let target = resolve_target(
            &encoder.problem,
            &[
                ("a", SpaceValue::Any),
                ("c", SpaceValue::Any),
                ("b", required),
            ],
        );
        let assignment = target_map(&encoder.problem, &target);
        Ok(mk_not_trap_space_formula(&encoder, &assignment))
    };

    // Two positive monotone regulators: required `0` checks the maximum `(1, 1)`, required `1`
    // checks the minimum `(0, 0)`, each with exactly one function application.
    for (required, expected) in [(SpaceValue::Zero, true), (SpaceValue::One, false)] {
        let formula = make_formula("a ->? b\nc ->? b\n", required)?;
        let applications = extract_function_applications(&formula);
        assert_eq!(
            applications.len(),
            1,
            "the extreme-point expansion must produce one application: {formula}"
        );
        let arguments = applications
            .iter()
            .next()
            .expect("there is one application")
            .children();
        assert_eq!(arguments.len(), 2);
        for argument in arguments {
            assert_eq!(
                argument.as_bool().and_then(|it| it.as_bool()),
                Some(expected),
                "wrong extreme point in {formula}"
            );
        }
    }

    // Without monotonicity declarations the same box is enumerated concretely (4 points).
    let non_monotone = make_formula("a -?? b\nc -?? b\n", SpaceValue::Zero)?;
    assert_eq!(extract_function_applications(&non_monotone).len(), 4);

    // A fully specified monotone function no longer needs fresh witness constants.
    let fully_specified = make_formula(
        "a ->? b\nc ->? b\n$a: 1\n$c: 1\n$b: (a & c)\n",
        SpaceValue::Zero,
    )?;
    let text = fully_specified.to_string();
    assert!(
        !text.contains("__trap_space_witness"),
        "a monotone fully specified function must not use fresh witnesses: {text}"
    );
    Ok(())
}

/// End-to-end maximal trap space enumeration agrees with the exhaustive oracle when
/// monotonicity constraints (positive, negative, mixed, and fully specified) are declared.
/// Targets fix at least one variable, the expectations are asserted not to be just the target,
/// and uninterpreted cases also assert that removing monotonicity changes the expectation.
#[test]
fn matches_oracle_with_monotonicity() -> Result<(), anyhow::Error> {
    // Positive and negative monotonicity on uninterpreted functions. `a` has two non-monotone
    // regulators (16 tables); `b` is positive in `a`, negative in `b` (6 tables) = 96 networks.
    let uninterpreted = "a -?? a\nb -?? a\na ->? b\nb -|? b\n";
    let uninterpreted_plain = "a -?? a\nb -?? a\na -?? b\nb -?? b\n";
    check_target_changes_with_monotonicity(
        uninterpreted,
        uninterpreted_plain,
        &[("a", SpaceValue::Any), ("b", SpaceValue::Zero)],
    )?;
    check_target_changes_with_monotonicity(
        uninterpreted,
        uninterpreted_plain,
        &[("a", SpaceValue::Any), ("b", SpaceValue::One)],
    )?;
    // A position constraint excludes part of the target: `M ⊆ target` with `a = *`, `b = 0`
    // and `M ∩ avoid = ∅` for the point `a = 0, b = 0` leaves only the point `a = 1, b = 0`.
    let constrained = check_target_with_avoid(
        uninterpreted,
        &[("a", SpaceValue::Any), ("b", SpaceValue::Zero)],
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Zero)],
    )?;
    assert_eq!(
        constrained,
        BTreeSet::from([vec![SpaceValue::One, SpaceValue::Zero]]),
        "the avoid constraint must leave only the point `a = 1, b = 0`"
    );

    // A non-monotone argument mixed with a monotone one.
    let mixed = "a -?? c\na ->? b\nb -|? c\n";
    let mixed_plain = "a -?? c\na -?? b\nb -?? c\n";
    check_target_changes_with_monotonicity(
        mixed,
        mixed_plain,
        &[
            ("a", SpaceValue::Zero),
            ("b", SpaceValue::Any),
            ("c", SpaceValue::Zero),
        ],
    )?;
    check_target_changes_with_monotonicity(
        mixed,
        mixed_plain,
        &[
            ("a", SpaceValue::Any),
            ("b", SpaceValue::Zero),
            ("c", SpaceValue::Any),
        ],
    )?;
    check_target_changes_with_monotonicity(
        mixed,
        mixed_plain,
        &[
            ("a", SpaceValue::Any),
            ("b", SpaceValue::Any),
            ("c", SpaceValue::Zero),
        ],
    )?;

    // Fully specified monotone update functions: the oracle must be the single specified
    // network, not all monotone networks.
    let fully_positive = "a ->? b\nb ->? a\n$a: b\n$b: a\n";
    let fully_negative = "a -|? b\nb -|? a\n$a: 1\n$b: !a\n";
    for (aeon, targets) in [
        (
            fully_positive,
            vec![
                vec![("a", SpaceValue::Zero), ("b", SpaceValue::Any)],
                vec![("a", SpaceValue::Any), ("b", SpaceValue::Zero)],
            ],
        ),
        (
            fully_negative,
            vec![
                vec![("a", SpaceValue::Any), ("b", SpaceValue::Zero)],
                vec![("a", SpaceValue::Zero), ("b", SpaceValue::Any)],
                vec![("a", SpaceValue::One), ("b", SpaceValue::One)],
            ],
        ),
    ] {
        let problem = problem_from_aeon(aeon)?;
        assert_eq!(
            Oracle::new(&problem).networks.len(),
            1,
            "a fully specified problem must have a single-network oracle ({aeon:?})"
        );
        for target in targets {
            let expected = check_constraints(aeon, Some(&target), None, None, false)?;
            assert_nontrivial_expected(aeon, &target, &expected)?;
        }
    }
    // `a = 1, b = *` is a trap space of the fully specified network, but `M ∩ avoid = ∅` for
    // `avoid = (a = 1, b = 1)` excludes it, so the maximal remaining constrained trap space is
    // the fixed point `a = 1, b = 0`.
    let constrained = check_target_with_avoid(
        fully_negative,
        &[("a", SpaceValue::One), ("b", SpaceValue::Any)],
        &[("a", SpaceValue::One), ("b", SpaceValue::One)],
    )?;
    assert_eq!(
        constrained,
        BTreeSet::from([vec![SpaceValue::One, SpaceValue::Zero]]),
        "the fixed point must be maximal among the constrained trap spaces"
    );
    Ok(())
}

/// Two variables with both variables as regulators: 16 functions per variable, 256 networks.
#[test]
fn matches_oracle_for_two_variables() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    check_target(aeon, &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)])?;
    check_target(aeon, &[("a", SpaceValue::Any), ("b", SpaceValue::One)])?;
    check_target(aeon, &[("a", SpaceValue::Any), ("b", SpaceValue::Any)])?;
    check_target(aeon, &[("a", SpaceValue::Zero), ("b", SpaceValue::Zero)])?;
    check_target(aeon, &[("a", SpaceValue::One), ("b", SpaceValue::Any)])?;

    // Position constraints: `M ⊆ target` with `a = 0` and `M ∩ avoid = ∅` for the point
    // `a = 0, b = 0` leave only the point `a = 0, b = 1`.
    let expected = check_target_with_avoid(
        aeon,
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)],
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Zero)],
    )?;
    assert_eq!(
        expected,
        BTreeSet::from([vec![SpaceValue::Zero, SpaceValue::One]]),
        "only the point `a = 0, b = 1` satisfies both constraints"
    );
    // Without the avoid constraint the larger trap space `a = 0, b = *` is reported as well.
    let unconstrained = check_target(aeon, &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)])?;
    assert!(unconstrained.contains(&vec![SpaceValue::Zero, SpaceValue::Any]));
    Ok(())
}

/// Concrete fixed variable perturbations (a knockout and an over-expression) match the
/// exhaustive oracle over all networks for every monotonicity encoding.
#[test]
fn matches_oracle_with_variable_perturbation() -> Result<(), anyhow::Error> {
    let graph = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    let aeon = format!(
        "{graph}\
        #! perturbation : declare : ko_a\n\
        #! perturbation : ko_a : must : variable : a : 0\n\
        #! perturbation : declare : oe_b\n\
        #! perturbation : oe_b : must : variable : b : 1\n"
    );

    for target in [
        &[("a", SpaceValue::Any), ("b", SpaceValue::Any)][..],
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)][..],
        &[("a", SpaceValue::Any), ("b", SpaceValue::Zero)][..],
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Zero)][..],
    ] {
        check_perturbed_target(&aeon, "ko_a", target)?;
    }
    for target in [
        &[("a", SpaceValue::Any), ("b", SpaceValue::Any)][..],
        &[("a", SpaceValue::Any), ("b", SpaceValue::One)][..],
        &[("a", SpaceValue::One), ("b", SpaceValue::Any)][..],
        &[("a", SpaceValue::Zero), ("b", SpaceValue::One)][..],
    ] {
        check_perturbed_target(&aeon, "oe_b", target)?;
    }
    Ok(())
}

/// Concrete fixed regulation perturbations match the exhaustive oracle over all networks for
/// every monotonicity encoding. Both perturbed targets have two regulators, so the perturbed
/// argument has to be replaced while the other regulator remains free.
#[test]
fn matches_oracle_with_regulation_perturbation() -> Result<(), anyhow::Error> {
    let graph = "a -?? b\na -?? c\nb -?? c\nb -?? b\n";
    let aeon = format!(
        "{graph}\
        #! perturbation : declare : reg_a_c_0\n\
        #! perturbation : reg_a_c_0 : must : regulation : a : c : 0\n\
        #! perturbation : declare : reg_b_c_1\n\
        #! perturbation : reg_b_c_1 : must : regulation : b : c : 1\n"
    );

    for target in [
        &[
            ("a", SpaceValue::Any),
            ("b", SpaceValue::Any),
            ("c", SpaceValue::Any),
        ][..],
        &[
            ("a", SpaceValue::Any),
            ("b", SpaceValue::Any),
            ("c", SpaceValue::Zero),
        ][..],
        &[
            ("a", SpaceValue::Any),
            ("b", SpaceValue::Any),
            ("c", SpaceValue::One),
        ][..],
    ] {
        check_perturbed_target(&aeon, "reg_a_c_0", target)?;
    }
    for target in [
        &[
            ("a", SpaceValue::Any),
            ("b", SpaceValue::Any),
            ("c", SpaceValue::Any),
        ][..],
        &[
            ("a", SpaceValue::Any),
            ("b", SpaceValue::Any),
            ("c", SpaceValue::Zero),
        ][..],
    ] {
        check_perturbed_target(&aeon, "reg_b_c_1", target)?;
    }
    Ok(())
}

/// Perturbations that make the target infeasible yield an empty result, excluding the target
/// works under a perturbation, and a perturbation mixing a variable and a regulation entry is
/// applied consistently.
#[test]
fn perturbation_edge_cases_match_oracle() -> Result<(), anyhow::Error> {
    let graph = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    let aeon = format!(
        "{graph}\
        #! perturbation : declare : ko_a\n\
        #! perturbation : ko_a : must : variable : a : 0\n\
        #! perturbation : declare : oe_b\n\
        #! perturbation : oe_b : must : variable : b : 1\n\
        #! perturbation : declare : combo\n\
        #! perturbation : combo : must : variable : a : 1\n\
        #! perturbation : combo : must : regulation : b : b : 0\n"
    );

    // A target inconsistent with the perturbation admits no trap space.
    for (perturbation, target) in [
        (
            "ko_a",
            &[("a", SpaceValue::One), ("b", SpaceValue::Any)][..],
        ),
        (
            "oe_b",
            &[("a", SpaceValue::Any), ("b", SpaceValue::Zero)][..],
        ),
    ] {
        let expected = check_perturbed_target_allowing_empty(&aeon, perturbation, target)?;
        assert!(expected.is_empty(), "perturbation {perturbation}");
    }

    // Position constraints also work under a perturbation: `M ⊆ target` (`a = 0`, `b = *`) and
    // `M ∩ avoid = ∅` for `a = 0, b = 0` leave only the point `a = 0, b = 1`.
    let expected = check_constraints(
        &aeon,
        Some(&[("a", SpaceValue::Zero), ("b", SpaceValue::Any)]),
        Some(&[("a", SpaceValue::Zero), ("b", SpaceValue::Zero)]),
        Some("ko_a"),
        true,
    )?;
    assert_eq!(
        expected,
        BTreeSet::from([vec![SpaceValue::Zero, SpaceValue::One]])
    );

    // A perturbation mixing a variable entry and a regulation entry.
    check_perturbed_target(
        &aeon,
        "combo",
        &[("a", SpaceValue::Any), ("b", SpaceValue::Any)],
    )?;
    check_perturbed_target(
        &aeon,
        "combo",
        &[("a", SpaceValue::One), ("b", SpaceValue::Any)],
    )?;
    Ok(())
}

/// Declaring a perturbation (and even running a perturbed enumeration) does not change the
/// wild-type enumeration result.
#[test]
fn perturbation_declaration_does_not_change_wild_type_results() -> Result<(), anyhow::Error> {
    let graph = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    let with_perturbation = format!(
        "{graph}\
        #! perturbation : declare : p\n\
        #! perturbation : p : must : variable : a : 0\n\
        #! perturbation : p : must : regulation : b : b : 1\n"
    );
    let target = [("a", SpaceValue::Zero), ("b", SpaceValue::Any)];
    let oracle_problem = problem_from_aeon(graph)?;
    let target_values = resolve_target(&oracle_problem, &target);
    let expected = Oracle::new(&oracle_problem).maximal_trap_spaces(Some(&target_values), None);
    let make_problem = |aeon: &str| -> Result<InferenceProblem, anyhow::Error> {
        let mut problem = problem_from_aeon(aeon)?;
        declare_space_constraints(&mut problem, Some(&target_values), None)?;
        Ok(problem)
    };

    for encoding in MONOTONICITY_ENCODINGS {
        let baseline = enumerate_maximal_trap_spaces(
            make_problem(graph)?,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert_eq!(
            result_set(&problem_from_aeon(graph)?, &baseline),
            expected,
            "baseline encoding `{encoding:?}`"
        );

        let declared = enumerate_maximal_trap_spaces(
            make_problem(&with_perturbation)?,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert_eq!(
            result_set(&problem_from_aeon(graph)?, &declared),
            expected,
            "declared perturbation encoding `{encoding:?}`"
        );

        // A perturbed enumeration followed by a fresh wild-type one is still unaffected.
        let perturbed = enumerate_maximal_trap_spaces(
            make_problem(&with_perturbation)?,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                perturbation: Some("p".to_string()),
                ..Default::default()
            },
        )?;
        assert!(
            !perturbed.is_empty(),
            "perturbed enumeration encoding `{encoding:?}`"
        );
        let after = enumerate_maximal_trap_spaces(
            make_problem(&with_perturbation)?,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert_eq!(
            result_set(&problem_from_aeon(graph)?, &after),
            expected,
            "after perturbed enumeration encoding `{encoding:?}`"
        );
    }
    Ok(())
}

/// The streaming callback reports the same spaces as the vector API, respects `max_solutions`,
/// and propagates callback errors.
#[test]
fn callback_and_limit() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    let oracle_problem = problem_from_aeon(aeon)?;
    let target_values = resolve_target(
        &oracle_problem,
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)],
    );
    let oracle = Oracle::new(&oracle_problem);
    let expected = oracle.maximal_trap_spaces(Some(&target_values), None);
    assert!(expected.len() > 1, "the test requires several spaces");
    let make_problem = || -> Result<InferenceProblem, anyhow::Error> {
        let mut problem = problem_from_aeon(aeon)?;
        declare_space_constraints(&mut problem, Some(&target_values), None)?;
        Ok(problem)
    };

    let options = MaximalTrapSpacesOptions {
        encoding: MONOTONICITY_ENCODINGS[0],
        ..Default::default()
    };

    // Streaming callback reports every expected space exactly once.
    let problem = problem_from_aeon(aeon)?;
    let variables = problem.variables().collect::<Vec<_>>();
    let mut streamed = Vec::new();
    let count = for_each_maximal_trap_space(make_problem()?, "M", &options, |space| {
        streamed.push(
            variables
                .iter()
                .map(|variable| space[variable])
                .collect::<Vec<_>>(),
        );
        Ok(())
    })?;
    assert_eq!(count, streamed.len());
    assert_eq!(streamed.len(), expected.len());
    assert_eq!(streamed.into_iter().collect::<BTreeSet<_>>(), expected);

    // A limit stops the enumeration early in both the callback and vector APIs.
    for limit in [0, 1, 2] {
        let mut calls = 0;
        let count = for_each_maximal_trap_space(
            make_problem()?,
            "M",
            &MaximalTrapSpacesOptions {
                max_solutions: Some(limit),
                ..options.clone()
            },
            |_| {
                calls += 1;
                Ok(())
            },
        )?;
        assert_eq!(count, calls);
        assert_eq!(count, limit.min(expected.len()), "limit {limit}");

        let result = enumerate_maximal_trap_spaces(
            make_problem()?,
            "M",
            &MaximalTrapSpacesOptions {
                max_solutions: Some(limit),
                ..options.clone()
            },
        )?;
        assert_eq!(result.len(), count, "limit {limit}");
    }

    // Callback errors stop the enumeration and are propagated.
    let error = for_each_maximal_trap_space(make_problem()?, "M", &options, |_| {
        Err(anyhow::anyhow!("stop now"))
    })
    .expect_err("the callback error must be propagated");
    assert!(error.to_string().contains("stop now"), "{error}");
    Ok(())
}

/// Three variables, each with two regulators: `16^3 = 4096` networks. The result contains
/// nested spaces, so conditional blocking across networks matters: an unconditional
/// subspace blocker would drop the smaller space after the larger one was reported.
#[test]
fn matches_oracle_for_three_variables() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\na -?? b\nb -?? b\nb -?? c\nc -?? a\nc -?? c\n";
    let expected = check_target(
        aeon,
        &[
            ("a", SpaceValue::Zero),
            ("b", SpaceValue::Any),
            ("c", SpaceValue::Any),
        ],
    )?;
    assert!(
        has_nested_pair(&expected),
        "the oracle result must contain a nested pair so that conditional blocking matters: \
         {expected:?}"
    );
    check_target(
        aeon,
        &[
            ("a", SpaceValue::Zero),
            ("b", SpaceValue::Zero),
            ("c", SpaceValue::Any),
        ],
    )?;
    Ok(())
}

/// A position constraint that excludes a larger trap space makes a smaller trap space maximal.
/// The network `f_a = 1, f_b = 1, f_c = c` has the universal trap space and, below it,
/// `a = 1, b = 1, c = *` with its subspaces `c = 0` and `c = 1`. The constraint
/// `M ⊆ target` (`b = 1`) and `M ∩ avoid = ∅` for `avoid = (a = 0)` excludes the universal trap
/// space and forces `a = 1`; only the inclusion-maximal constrained trap space
/// `a = 1, b = 1, c = *` may be reported.
#[test]
fn position_constraints_make_smaller_trap_space_maximal() -> Result<(), anyhow::Error> {
    let graph = "a -?? a\nb -?? b\nc -?? c\n$a: 1\n$b: 1\n$c: c\n";
    let target = [
        ("a", SpaceValue::Any),
        ("b", SpaceValue::One),
        ("c", SpaceValue::Any),
    ];
    let avoid = [
        ("a", SpaceValue::Zero),
        ("b", SpaceValue::Any),
        ("c", SpaceValue::Any),
    ];
    let expected = BTreeSet::from([vec![SpaceValue::One, SpaceValue::One, SpaceValue::Any]]);

    // Oracle test over the (single fully specified) network.
    let oracle_expected = check_constraints(graph, Some(&target), Some(&avoid), None, true)?;
    assert_eq!(oracle_expected, expected);
    // Without `avoid`, the larger trap space `a = *, b = 1, c = *` is reported instead.
    let without_avoid = check_constraints(graph, Some(&target), None, None, true)?;
    assert!(
        without_avoid.contains(&vec![SpaceValue::Any, SpaceValue::One, SpaceValue::Any]),
        "the avoid constraint must exclude a larger trap space: {without_avoid:?}"
    );

    // The same result with both relations written as `.aeon` annotations.
    let annotation_aeon = format!(
        "{graph}\
         #! space : declare : M\n\
         #! space : declare : target\n\
         #! comparison : equal : `#target/a` : `*` :\n\
         #! comparison : equal : `#target/b` : 1 :\n\
         #! comparison : equal : `#target/c` : `*` :\n\
         #! space : declare : avoid\n\
         #! comparison : equal : `#avoid/a` : 0 :\n\
         #! comparison : equal : `#avoid/b` : `*` :\n\
         #! comparison : equal : `#avoid/c` : `*` :\n\
         #! space : subspace : M : target :\n\
         #! space : disjoint : M : avoid :\n"
    );
    for encoding in MONOTONICITY_ENCODINGS {
        let problem = problem_from_aeon(&annotation_aeon)?;
        let result = enumerate_maximal_trap_spaces(
            problem,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        let problem = problem_from_aeon(&annotation_aeon)?;
        assert_eq!(
            result_set(&problem, &result),
            expected,
            "encoding `{encoding:?}`"
        );
        assert_eq!(result.len(), 1, "encoding `{encoding:?}`");
    }
    Ok(())
}

/// The example model with position constraints declares `M` and `space : trap_space : M`
/// itself: the user trap-space constraint is an ordinary constraint and the enumerator adds its
/// own copy without error, so `M` (fixed to `a = 1, b = 0`) is the only reported space.
#[test]
fn declared_trap_space_example_model_enumerates() -> Result<(), anyhow::Error> {
    let aeon = include_str!("../../../data/example_trap_space/position-constraints.aeon");
    for encoding in MONOTONICITY_ENCODINGS {
        let problem = problem_from_aeon(aeon)?;
        let variables = problem.variables().collect::<Vec<_>>();
        let result = enumerate_maximal_trap_spaces(
            problem,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert_eq!(
            result,
            vec![BTreeMap::from([
                (variables[0], SpaceValue::One),
                (variables[1], SpaceValue::Zero),
            ])],
            "encoding `{encoding:?}`"
        );
    }
    Ok(())
}

/// With no user constraint on `M`, the universal space is the only maximal trap space of every
/// network (and it is always a trap space).
#[test]
fn unconstrained_space_reports_only_the_universal_space() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    let expected = check_unconstrained(aeon)?;
    assert_eq!(
        expected,
        BTreeSet::from([vec![SpaceValue::Any, SpaceValue::Any]])
    );
    for encoding in MONOTONICITY_ENCODINGS {
        let mut problem = problem_from_aeon(aeon)?;
        problem.declare_space("M")?;
        let variables = problem.variables().collect::<Vec<_>>();
        let result = enumerate_maximal_trap_spaces(
            problem,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert_eq!(result.len(), 1, "encoding `{encoding:?}`");
        assert_eq!(result[0].len(), variables.len(), "encoding `{encoding:?}`");
        assert!(
            result[0].values().all(|value| *value == SpaceValue::Any),
            "encoding `{encoding:?}`: {:?}",
            result[0]
        );
    }
    Ok(())
}

/// Constraint sets that cannot be satisfied together return an empty result, not an error.
#[test]
fn unsatisfiable_constraint_set_returns_empty() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\nb -?? b\n";

    // `M ⊆ target` fixes both variables to `0`, while `M ∩ avoid = ∅` forbids the only
    // resulting point (spaces are never empty).
    let target = [("a", SpaceValue::Zero), ("b", SpaceValue::Zero)];
    let avoid = [("a", SpaceValue::Zero), ("b", SpaceValue::Zero)];
    let expected = check_constraints(aeon, Some(&target), Some(&avoid), None, false)?;
    assert!(expected.is_empty());

    // `avoid` is the universal space, which intersects every non-empty space.
    let universal = [("a", SpaceValue::Any), ("b", SpaceValue::Any)];
    let expected = check_constraints(aeon, None, Some(&universal), None, false)?;
    assert!(expected.is_empty());

    // A target subspace and an avoid space that overlap on every fixed variable are
    // unsatisfiable together: `M` has `a = 0` and `avoid` has `a = 0` and `b = *`.
    let expected = check_constraints(
        aeon,
        Some(&[("a", SpaceValue::Zero), ("b", SpaceValue::Any)]),
        Some(&[("a", SpaceValue::Zero), ("b", SpaceValue::Any)]),
        None,
        false,
    )?;
    assert!(expected.is_empty());
    Ok(())
}

/// The enumerator uses exactly the named declared space and adds no hidden space or bindings:
/// two differently constrained spaces in the same problem yield their own maximal trap spaces.
#[test]
fn enumerates_the_named_declared_space() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\nb -?? b\n";
    let options = MaximalTrapSpacesOptions::default();
    let reference = problem_from_aeon(aeon)?;
    let a = reference.find_variable("a").expect("`a` exists");
    let b = reference.find_variable("b").expect("`b` exists");
    let build = || -> Result<InferenceProblem, anyhow::Error> {
        let mut problem = problem_from_aeon(aeon)?;
        // A declared space may use the name the old implementation used internally, and other
        // spaces may exist without affecting the enumeration.
        problem.declare_space("__maximal_trap_space")?;
        problem.declare_space("other")?;
        problem.assert_constraint(VariableInSpaceBinding::new(
            "__maximal_trap_space",
            a,
            BTreeSet::from([SpaceValue::Zero]),
        ))?;
        problem.assert_constraint(VariableInSpaceBinding::new(
            "other",
            b,
            BTreeSet::from([SpaceValue::One]),
        ))?;
        Ok(problem)
    };

    let first = enumerate_maximal_trap_spaces(build()?, "__maximal_trap_space", &options)?;
    assert!(!first.is_empty());
    assert!(first.iter().all(|space| space.len() == 2));
    assert!(
        first.iter().all(|space| space[&a] == SpaceValue::Zero),
        "the first enumeration must respect `a = 0`"
    );
    // `a = 0, b = *` is a trap space of some network, so the result is not just the point.
    assert!(
        first
            .iter()
            .any(|space| space[&a] == SpaceValue::Zero && space[&b] == SpaceValue::Any),
        "the unconstrained part of the declared space must stay free: {first:?}"
    );

    let second = enumerate_maximal_trap_spaces(build()?, "other", &options)?;
    assert!(!second.is_empty());
    assert!(
        second.iter().all(|space| space[&b] == SpaceValue::One),
        "the second enumeration must respect `b = 1`: {second:?}"
    );
    assert!(
        second
            .iter()
            .any(|space| space[&a] == SpaceValue::Any && space[&b] == SpaceValue::One),
        "the other space is unconstrained in `a`: {second:?}"
    );
    Ok(())
}

/// An UNSAT inference problem returns an empty result, not an error. Both an unsatisfiable
/// solver constraint and a failing sidecar check are covered.
#[test]
fn unsat_problem_returns_empty_result() -> Result<(), anyhow::Error> {
    let models = [
        // `f_a = 0`, so `a = 1` cannot be a trap space.
        "a -?? a\n$a: 0\n\
         #! space : declare : M\n\
         #! space : declare : impossible\n\
         #! comparison : equal : `#impossible/a` : 1 :\n\
         #! space : trap_space : impossible :\n",
        // The fully specified function breaks the declared monotonicity; sidecars fail.
        "a -> out\nb -| out\n$out: a & b\n\
         #! space : declare : M\n",
    ];
    for aeon in models {
        for encoding in MONOTONICITY_ENCODINGS {
            let problem = problem_from_aeon(aeon)?;
            let result = enumerate_maximal_trap_spaces(
                problem,
                "M",
                &MaximalTrapSpacesOptions {
                    encoding,
                    ..Default::default()
                },
            )?;
            assert!(result.is_empty(), "encoding `{encoding:?}`: {result:?}");
        }
    }
    Ok(())
}

/// An undeclared space and a non-Boolean model are rejected with clear errors.
#[test]
fn invalid_spaces_are_rejected() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\nb -?? b\n";
    let options = MaximalTrapSpacesOptions::default();

    // The selected space must be declared in the problem.
    let problem = problem_from_aeon(aeon)?;
    let error = enumerate_maximal_trap_spaces(problem, "missing", &options)
        .expect_err("an undeclared space must be rejected");
    assert!(
        error
            .to_string()
            .contains("does not declare space `missing`"),
        "{error}"
    );

    // A space declared in another problem does not count.
    let mut other_problem = problem_from_aeon(aeon)?;
    other_problem.declare_space("elsewhere")?;
    let problem = problem_from_aeon(aeon)?;
    let error = enumerate_maximal_trap_spaces(problem, "elsewhere", &options)
        .expect_err("a space of another problem must be rejected");
    assert!(
        error.to_string().contains("does not declare space"),
        "{error}"
    );

    // A non-Boolean model is rejected by the existing space validation.
    let mut problem = InferenceProblem::new();
    let _variable = problem.declare_variable("x", (0, 2));
    problem.declare_space("M")?;
    let error = enumerate_maximal_trap_spaces(problem, "M", &options)
        .expect_err("a non-Boolean model must be rejected");
    assert!(error.to_string().contains("Boolean"), "{error}");
    Ok(())
}

/// Soft constraints (ordinary or `all_fixed_points` properties) are rejected explicitly.
#[test]
fn rejects_soft_constraints() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\nb -?? b\n";
    let options = MaximalTrapSpacesOptions::default();
    let build_problem = || -> Result<InferenceProblem, anyhow::Error> {
        let mut problem = problem_from_aeon(aeon)?;
        problem.declare_space("M")?;
        Ok(problem)
    };

    // An ordinary soft constraint is rejected rather than silently treated as hard.
    let mut problem = build_problem()?;
    assert!(problem.declare_state("s"));
    problem.assert_constraint(SoftConstraint::with_weight(
        StateIsFixedPoint::new("s"),
        BigRational::one(),
    ))?;
    let error = enumerate_maximal_trap_spaces(problem, "M", &options)
        .expect_err("soft constraints must be rejected");
    assert!(error.to_string().contains("soft"), "{error}");

    // A soft `all_fixed_points` property is rejected as well.
    let soft_model = include_str!("../../../data/example_simple/all-fixed-points-soft.aeon");
    let mut problem = problem_from_aeon_with(soft_model, true)?;
    problem.declare_space("M")?;
    let error = enumerate_maximal_trap_spaces(problem, "M", &options)
        .expect_err("soft `all_fixed_points` properties must be rejected");
    assert!(error.to_string().contains("soft"), "{error}");
    Ok(())
}

/// Inferred (`?`) values and candidate (`may`) entries are rejected when selected as the
/// perturbation context, with an error that points to the tracking issue. An undeclared
/// perturbation name is rejected as well.
#[test]
fn rejects_unsupported_perturbation_forms() -> Result<(), anyhow::Error> {
    let graph = "a -?? a\nb -?? b\n";
    let build = |annotations: &str| -> Result<InferenceProblem, anyhow::Error> {
        problem_from_aeon(&format!("{graph}#! space : declare : M\n{annotations}"))
    };
    let select = |perturbation: &str| MaximalTrapSpacesOptions {
        perturbation: Some(perturbation.to_string()),
        ..Default::default()
    };

    for (annotations, expected) in [
        (
            "#! perturbation : declare : p\n\
             #! perturbation : p : must : variable : a : ?\n",
            [
                "only supports concrete fixed perturbations",
                "inferred",
                "issues/18",
            ]
            .as_slice(),
        ),
        (
            "#! perturbation : declare : p\n\
             #! perturbation : p : may : variable : a : 0\n",
            [
                "only supports concrete fixed perturbations",
                "candidate",
                "issues/18",
            ]
            .as_slice(),
        ),
        (
            "#! perturbation : declare : p\n\
             #! perturbation : p : may : variable : a : ?\n",
            ["candidate", "inferred", "issues/18"].as_slice(),
        ),
        (
            "#! perturbation : declare : p\n\
             #! perturbation : p : must : regulation : a : a : ?\n",
            [
                "only supports concrete fixed perturbations",
                "inferred",
                "issues/18",
            ]
            .as_slice(),
        ),
    ] {
        let problem = build(annotations)?;
        let error = enumerate_maximal_trap_spaces(problem, "M", &select("p"))
            .expect_err("unsupported perturbation forms must be rejected");
        let message = error.to_string();
        for expected in expected {
            assert!(
                message.contains(expected),
                "`{expected}` missing from: {message}"
            );
        }
    }

    // A perturbation name that the problem does not declare.
    let problem = build("")?;
    let error = enumerate_maximal_trap_spaces(problem, "M", &select("missing"))
        .expect_err("an undeclared perturbation must be rejected");
    assert!(
        error
            .to_string()
            .contains("does not declare perturbation `missing`"),
        "{error}"
    );

    // Wild type remains the default: an unsupported perturbation is only rejected when it is
    // selected as the context, not when it merely appears in the problem.
    let problem = build(
        "#! perturbation : declare : p\n\
         #! perturbation : p : must : variable : a : ?\n",
    )?;
    let result = enumerate_maximal_trap_spaces(problem, "M", &MaximalTrapSpacesOptions::default())?;
    assert_eq!(result.len(), 1);
    Ok(())
}

/// A level can be UNSAT while a later level is SAT: for `M ⊆ target` with `a=0, b=*`, the
/// constraint forces `a = 0`; level `k = 0` is UNSAT (a variable is fixed), level `k = 1` admits
/// only `a = 0, b = *` which is not a trap space of the fully specified network (`f_a = b`), and
/// at `k = 2` fixing `b = 0` yields the trap space `a = 0, b = 0`.
#[test]
fn intermediate_unsat_level_continues_to_later_levels() -> Result<(), anyhow::Error> {
    let aeon = "b -?? a\nb -?? b\n$a: b\n$b: 0\n";
    for encoding in MONOTONICITY_ENCODINGS {
        let mut problem = problem_from_aeon(aeon)?;
        let a = problem.find_variable("a").expect("`a` exists");
        let b = problem.find_variable("b").expect("`b` exists");
        let target_values =
            resolve_target(&problem, &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)]);
        declare_space_constraints(&mut problem, Some(&target_values), None)?;
        let result = enumerate_maximal_trap_spaces(
            problem,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        let expected = vec![BTreeMap::from([
            (a, SpaceValue::Zero),
            (b, SpaceValue::Zero),
        ])];
        assert_eq!(result, expected, "encoding `{encoding:?}`");
    }
    Ok(())
}

/// Hard `all_fixed_points` properties are enforced by the CEGAR extension during the
/// enumeration; the oracle filters networks by the same property.
#[test]
fn hard_all_fixed_points_matches_oracle() -> Result<(), anyhow::Error> {
    let property = "#! all_fixed_points : no_a0 : when : equal : `a` : `0` :\n\
                    #! all_fixed_points : no_a0 : then : equal : `a` : `1` :\n";
    let graph = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    let aeon = format!("{graph}{property}");
    let expected = check_target(&aeon, &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)])?;

    // The property must actually change the result; otherwise the test would not exercise CEGAR.
    let without_property = Oracle::new(&problem_from_aeon(graph)?);
    let expected_without =
        without_property.maximal_trap_spaces(Some(&[SpaceValue::Zero, SpaceValue::Any]), None);
    assert_ne!(
        expected, expected_without,
        "the hard property must affect the enumerated spaces"
    );
    Ok(())
}

// ---------------------------------------------------------------------------
// Minimal trap spaces: the dual of the maximal enumeration above.
// ---------------------------------------------------------------------------

/// Minimal trap spaces of the example model are its two fixed points: `000` and `111` are
/// singletons (no strict subspace exists), while the maximal trap spaces `00*` and `11*` have
/// them as subspaces. Also checks that the generic API with `extremum: Minimal` agrees with
/// the minimal wrapper and that the maximal wrapper still reports the maximal spaces.
#[test]
fn minimal_trap_spaces_of_example_model() -> Result<(), anyhow::Error> {
    let aeon = include_str!("../../../data/example_trap_space/maximal-trap-spaces.aeon");
    let problem = problem_from_aeon(aeon)?;
    let variables = problem.variables().collect::<Vec<_>>();
    let expected_minimal = BTreeSet::from([
        vec![SpaceValue::Zero, SpaceValue::Zero, SpaceValue::Zero],
        vec![SpaceValue::One, SpaceValue::One, SpaceValue::One],
    ]);
    let expected_maximal = BTreeSet::from([
        vec![SpaceValue::Zero, SpaceValue::Zero, SpaceValue::Any],
        vec![SpaceValue::One, SpaceValue::One, SpaceValue::Any],
    ]);
    for encoding in MONOTONICITY_ENCODINGS {
        let options = TrapSpaceEnumerationOptions {
            encoding,
            extremum: TrapSpaceExtremum::Minimal,
            ..Default::default()
        };
        let generic = enumerate_trap_spaces(problem_from_aeon(aeon)?, "M", &options)?;
        assert_eq!(
            result_set(&problem, &generic),
            expected_minimal,
            "generic minimal, encoding `{encoding:?}`"
        );
        let wrapped = enumerate_minimal_trap_spaces(
            problem_from_aeon(aeon)?,
            "M",
            &TrapSpaceEnumerationOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert_eq!(
            result_set(&problem, &wrapped),
            expected_minimal,
            "minimal wrapper, encoding `{encoding:?}`"
        );
        let maximal = enumerate_maximal_trap_spaces(
            problem_from_aeon(aeon)?,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert_eq!(
            result_set(&problem, &maximal),
            expected_maximal,
            "maximal, encoding `{encoding:?}`"
        );
        assert_eq!(variables.len(), 3);
    }
    Ok(())
}

/// The minimal example model (`minimal-trap-spaces.aeon`) has minimal trap spaces that are
/// not single states: `10*` and `01*`. Every update function flips its input, so no singleton
/// is a trap space and fixing `c` in `10*` / `01*` destroys trapness; the only maximal trap
/// space is the universal space.
#[test]
fn minimal_trap_spaces_example_has_star_minimal() -> Result<(), anyhow::Error> {
    let aeon = include_str!("../../../data/example_trap_space/minimal-trap-spaces.aeon");
    let problem = problem_from_aeon(aeon)?;
    let expected_minimal = BTreeSet::from([
        vec![SpaceValue::One, SpaceValue::Zero, SpaceValue::Any],
        vec![SpaceValue::Zero, SpaceValue::One, SpaceValue::Any],
    ]);
    let expected_maximal =
        BTreeSet::from([vec![SpaceValue::Any, SpaceValue::Any, SpaceValue::Any]]);
    for encoding in MONOTONICITY_ENCODINGS {
        let minimal = enumerate_minimal_trap_spaces(
            problem_from_aeon(aeon)?,
            "M",
            &TrapSpaceEnumerationOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert_eq!(
            result_set(&problem, &minimal),
            expected_minimal,
            "minimal, encoding `{encoding:?}`"
        );
        let maximal = enumerate_maximal_trap_spaces(
            problem_from_aeon(aeon)?,
            "M",
            &MaximalTrapSpacesOptions {
                encoding,
                ..Default::default()
            },
        )?;
        assert_eq!(
            result_set(&problem, &maximal),
            expected_maximal,
            "maximal, encoding `{encoding:?}`"
        );
    }
    Ok(())
}

/// Minimal trap spaces match the exhaustive oracle for two variables, with and without
/// position constraints, for every monotonicity encoding.
#[test]
fn minimal_matches_oracle_for_two_variables() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    check_minimal_target(aeon, &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)])?;
    check_minimal_target(aeon, &[("a", SpaceValue::Any), ("b", SpaceValue::One)])?;
    check_minimal_target(aeon, &[("a", SpaceValue::Any), ("b", SpaceValue::Any)])?;
    check_minimal_target(aeon, &[("a", SpaceValue::Zero), ("b", SpaceValue::Zero)])?;
    check_minimal_target(aeon, &[("a", SpaceValue::One), ("b", SpaceValue::Any)])?;

    let expected = check_minimal_target_with_avoid(
        aeon,
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)],
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Zero)],
    )?;
    assert_eq!(
        expected,
        BTreeSet::from([vec![SpaceValue::Zero, SpaceValue::One]]),
        "only the point `a = 0, b = 1` satisfies both constraints"
    );
    // Without the avoid constraint, `a = 0, b = *` is a (non-minimal) trap space of some
    // network, but it must not be reported: its subspace `a = 0, b = 0` is minimal there.
    // The unconstrained check exercises networks without fixed points, whose only minimal
    // trap space can be the universal space.
    check_minimal_unconstrained(aeon)?;
    Ok(())
}

/// Minimal trap spaces match the oracle under monotonicity declarations and perturbations.
#[test]
fn minimal_matches_oracle_with_monotonicity_and_perturbation() -> Result<(), anyhow::Error> {
    let uninterpreted = "a -?? a\nb -?? a\na ->? b\nb -|? b\n";
    check_minimal_target(
        uninterpreted,
        &[("a", SpaceValue::Any), ("b", SpaceValue::Zero)],
    )?;
    check_minimal_target(
        uninterpreted,
        &[("a", SpaceValue::Any), ("b", SpaceValue::One)],
    )?;
    let fully_positive = "a ->? b\nb ->? a\n$a: b\n$b: a\n";
    check_minimal_target(
        fully_positive,
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)],
    )?;
    check_minimal_target(
        fully_positive,
        &[("a", SpaceValue::Any), ("b", SpaceValue::Zero)],
    )?;

    let graph = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    let aeon = format!(
        "{graph}\
        #! perturbation : declare : ko_a\n\
        #! perturbation : ko_a : must : variable : a : 0\n\
        #! perturbation : declare : oe_b\n\
        #! perturbation : oe_b : must : variable : b : 1\n"
    );
    check_minimal_perturbed_target(
        &aeon,
        "ko_a",
        &[("a", SpaceValue::Any), ("b", SpaceValue::Any)],
    )?;
    check_minimal_perturbed_target(
        &aeon,
        "ko_a",
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)],
    )?;
    check_minimal_perturbed_target(
        &aeon,
        "oe_b",
        &[("a", SpaceValue::Any), ("b", SpaceValue::One)],
    )?;
    check_minimal_perturbed_target(
        &aeon,
        "oe_b",
        &[("a", SpaceValue::Zero), ("b", SpaceValue::One)],
    )?;
    Ok(())
}

/// A binding that excludes the singleton subspaces makes a larger trap space minimal.
/// The network `f_a = b, f_b = a, f_c = a` has fixed points `000` and `111` (minimal
/// trap spaces without constraints), but requiring `c = *` in `M` excludes every singleton;
/// the remaining minimal trap spaces are `00*` and `11*`. This is the minimal analogue of
/// `position_constraints_make_smaller_trap_space_maximal`.
#[test]
fn binding_makes_larger_trap_space_minimal() -> Result<(), anyhow::Error> {
    let aeon = "b -> a\na -> b\na -> c\n$a: b\n$b: a\n$c: a\n\
                #! space : declare : M\n\
                #! comparison : equal : `#M/c` : `*` :\n";
    let expected = BTreeSet::from([
        vec![SpaceValue::Zero, SpaceValue::Zero, SpaceValue::Any],
        vec![SpaceValue::One, SpaceValue::One, SpaceValue::Any],
    ]);
    for encoding in MONOTONICITY_ENCODINGS {
        let problem = problem_from_aeon(aeon)?;
        let result = enumerate_minimal_trap_spaces(
            problem,
            "M",
            &TrapSpaceEnumerationOptions {
                encoding,
                ..Default::default()
            },
        )?;
        let problem = problem_from_aeon(aeon)?;
        assert_eq!(
            result_set(&problem, &result),
            expected,
            "encoding `{encoding:?}`"
        );
    }
    Ok(())
}

/// Minimal enumeration walks levels from most fixed downwards: in this network the level
/// `k = 1` admits the trap space `a = *, b = 0`, but it is a superspace of the `k = 2`
/// trap space `a = 0, b = 0`, so the blocker added at `k = 2` must exclude it.
#[test]
fn minimal_intermediate_levels_block_superspaces() -> Result<(), anyhow::Error> {
    let aeon = "b -?? a\nb -?? b\n$a: b\n$b: 0\n";
    for encoding in MONOTONICITY_ENCODINGS {
        let mut problem = problem_from_aeon(aeon)?;
        let a = problem.find_variable("a").expect("`a` exists");
        let b = problem.find_variable("b").expect("`b` exists");
        let target_values =
            resolve_target(&problem, &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)]);
        declare_space_constraints(&mut problem, Some(&target_values), None)?;
        let result = enumerate_minimal_trap_spaces(
            problem,
            "M",
            &TrapSpaceEnumerationOptions {
                encoding,
                ..Default::default()
            },
        )?;
        let expected = vec![BTreeMap::from([
            (a, SpaceValue::Zero),
            (b, SpaceValue::Zero),
        ])];
        assert_eq!(result, expected, "encoding `{encoding:?}`");
    }
    Ok(())
}

/// The minimal streaming callback reports the same spaces as the vector API, respects
/// `max_solutions`, and propagates callback errors.
#[test]
fn minimal_callback_and_limit() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    let oracle_problem = problem_from_aeon(aeon)?;
    let target_values = resolve_target(
        &oracle_problem,
        &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)],
    );
    let oracle = Oracle::new(&oracle_problem);
    let expected = oracle.minimal_trap_spaces(Some(&target_values), None);
    assert!(expected.len() > 1, "the test requires several spaces");
    let make_problem = || -> Result<InferenceProblem, anyhow::Error> {
        let mut problem = problem_from_aeon(aeon)?;
        declare_space_constraints(&mut problem, Some(&target_values), None)?;
        Ok(problem)
    };
    let options = TrapSpaceEnumerationOptions {
        encoding: MONOTONICITY_ENCODINGS[0],
        ..Default::default()
    };
    let problem = problem_from_aeon(aeon)?;
    let variables = problem.variables().collect::<Vec<_>>();
    let mut streamed = Vec::new();
    let count = for_each_minimal_trap_space(make_problem()?, "M", &options, |space| {
        streamed.push(
            variables
                .iter()
                .map(|variable| space[variable])
                .collect::<Vec<_>>(),
        );
        Ok(())
    })?;
    assert_eq!(count, streamed.len());
    assert_eq!(streamed.into_iter().collect::<BTreeSet<_>>(), expected);

    for limit in [0, 1, 2] {
        let mut calls = 0;
        let count = for_each_minimal_trap_space(
            make_problem()?,
            "M",
            &TrapSpaceEnumerationOptions {
                max_solutions: Some(limit),
                ..options.clone()
            },
            |_| {
                calls += 1;
                Ok(())
            },
        )?;
        assert_eq!(count, calls);
        assert_eq!(count, limit.min(expected.len()), "limit {limit}");
        let result = enumerate_minimal_trap_spaces(
            make_problem()?,
            "M",
            &TrapSpaceEnumerationOptions {
                max_solutions: Some(limit),
                ..options.clone()
            },
        )?;
        assert_eq!(result.len(), count, "limit {limit}");
    }

    let error = for_each_minimal_trap_space(make_problem()?, "M", &options, |_| {
        Err(anyhow::anyhow!("stop now"))
    })
    .expect_err("the callback error must be propagated");
    assert!(error.to_string().contains("stop now"), "{error}");
    Ok(())
}

/// Validation failures (undeclared space, soft constraints) are reported for minimal
/// enumeration too, with the extremum named in the message.
#[test]
fn minimal_rejects_invalid_problems() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\nb -?? b\n";
    let options = TrapSpaceEnumerationOptions::default();
    let problem = problem_from_aeon(aeon)?;
    let error = enumerate_minimal_trap_spaces(problem, "missing", &options)
        .expect_err("an undeclared space must be rejected");
    assert!(
        error
            .to_string()
            .contains("does not declare space `missing`"),
        "{error}"
    );
    assert!(error.to_string().contains("minimal"), "{error}");

    let mut problem = problem_from_aeon(aeon)?;
    problem.declare_space("M")?;
    assert!(problem.declare_state("s"));
    problem.assert_constraint(SoftConstraint::with_weight(
        StateIsFixedPoint::new("s"),
        BigRational::one(),
    ))?;
    let error = enumerate_minimal_trap_spaces(problem, "M", &options)
        .expect_err("soft constraints must be rejected");
    assert!(error.to_string().contains("soft"), "{error}");
    assert!(error.to_string().contains("minimal"), "{error}");
    Ok(())
}
