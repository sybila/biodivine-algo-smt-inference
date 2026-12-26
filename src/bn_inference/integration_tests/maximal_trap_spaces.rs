//! Tests for [`crate::bn_inference::enumerate_maximal_trap_spaces`].
//!
//! The main tests compare the enumeration with an exhaustive oracle: for a small regulatory
//! graph, all Boolean networks are enumerated explicitly, each network's maximal trap spaces
//! inside the target are computed, and their union is taken. The helper tests for
//! `¬TrapSpace(X)` likewise compare the formula with exhaustive evaluation of the trap-space
//! condition.

use crate::bn_inference::constraints::{
    AllFixedPoints, CmpOp, ComparedValue, SoftConstraint, StateIsFixedPoint, ValueComparison,
};
use crate::bn_inference::integration_tests::{
    MONOTONICITY_ENCODINGS, problem_from_aeon, problem_from_aeon_with,
};
use crate::bn_inference::maximal_trap_spaces::mk_not_trap_space_formula;
use crate::bn_inference::{
    Encoder, InferenceProblem, MaximalTrapSpacesOptions, ProblemEncoder, SpaceValue,
    enumerate_maximal_trap_spaces, for_each_maximal_trap_space,
};
use biodivine_lib_param_bn::{BooleanNetwork, VariableId};
use num_rational::BigRational;
use num_traits::One;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use z3::ast::Bool;

/// A tiny truth-table representation of a Boolean network with `n` variables.
/// `tables[var][input]` is the output of `f_var` at the input encoded in `input` (least
/// significant bit = first regulator). The regulator list of each variable is given by `arity`.
struct Oracle {
    variables: Vec<VariableId>,
    index: BTreeMap<VariableId, usize>,
    networks: Vec<Vec<Vec<bool>>>,
    regulators: Vec<Vec<usize>>,
    properties: Vec<AllFixedPoints>,
}

/// All truth tables for `arity` arguments, each as a vector of length `2^arity`.
fn all_tables(arity: usize) -> Vec<Vec<bool>> {
    let inputs = 1usize << arity;
    let count = 1usize << inputs;
    (0..count)
        .map(|table| (0..inputs).map(|input| (table >> input) & 1 == 1).collect())
        .collect()
}

/// The truth tables of all update functions allowed by a problem with no monotonicity or
/// essentiality constraints (only the regulator sets matter).
fn all_networks(regulators: &[Vec<usize>]) -> Vec<Vec<Vec<bool>>> {
    // Mixed-radix product of the possible tables of each variable.
    let table_sets = regulators
        .iter()
        .map(|regs| all_tables(regs.len()))
        .collect::<Vec<_>>();
    let mut networks = vec![Vec::new()];
    for tables in table_sets {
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
        let networks = all_networks(&regulators);
        let properties = problem
            .constraints()
            .filter_map(|(constraint, _)| constraint.downcast_ref::<AllFixedPoints>().cloned())
            .collect();
        Oracle {
            variables,
            index,
            networks,
            regulators,
            properties,
        }
    }

    /// All spaces inside `target`, as vectors of per-variable values.
    fn spaces_in(target: &[SpaceValue]) -> Vec<Vec<SpaceValue>> {
        let mut spaces = vec![Vec::new()];
        for value in target {
            let choices: &[SpaceValue] = match value {
                SpaceValue::Any => &[SpaceValue::Zero, SpaceValue::One, SpaceValue::Any],
                other => std::slice::from_ref(other),
            };
            let mut extended = Vec::new();
            for space in &spaces {
                for choice in choices {
                    let mut candidate = space.clone();
                    candidate.push(*choice);
                    extended.push(candidate);
                }
            }
            spaces = extended;
        }
        spaces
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
            for (input, output) in network[variable].iter().enumerate().take(inputs) {
                // Skip inputs that are outside the space.
                let inside = regs
                    .iter()
                    .enumerate()
                    .all(|(i, regulator)| Self::allows(space[*regulator], (input >> i) & 1 == 1));
                if !inside {
                    continue;
                }
                if !Self::allows(space[variable], *output) {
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

    /// The union of the maximal trap spaces of every valid network, within `target`.
    fn maximal_trap_spaces(&self, target: &[SpaceValue]) -> BTreeSet<Vec<SpaceValue>> {
        self.maximal_trap_spaces_with(target, true)
    }

    /// Same as [`Oracle::maximal_trap_spaces`], optionally excluding `target` itself from the
    /// candidates.
    fn maximal_trap_spaces_with(
        &self,
        target: &[SpaceValue],
        include_target: bool,
    ) -> BTreeSet<Vec<SpaceValue>> {
        let all_spaces = Self::spaces_in(target);
        let spaces = all_spaces
            .iter()
            .filter(|space| include_target || space.as_slice() != target)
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

/// Check `enumerate_maximal_trap_spaces` against the exhaustive oracle for every monotonicity
/// encoding and return the expected set.
fn check_target(
    aeon: &str,
    target: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_target_with(aeon, target, true)
}

/// Same as [`check_target`], but with `include_target` set to `false`.
fn check_target_excluding(
    aeon: &str,
    target: &[(&str, SpaceValue)],
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    check_target_with(aeon, target, false)
}

fn check_target_with(
    aeon: &str,
    target: &[(&str, SpaceValue)],
    include_target: bool,
) -> Result<BTreeSet<Vec<SpaceValue>>, anyhow::Error> {
    let oracle_problem = problem_from_aeon(aeon)?;
    let target_values = resolve_target(&oracle_problem, target);
    let oracle = Oracle::new(&oracle_problem);
    let expected = oracle.maximal_trap_spaces_with(&target_values, include_target);
    assert!(
        !expected.is_empty(),
        "the oracle must find at least one maximal trap space"
    );

    for encoding in MONOTONICITY_ENCODINGS {
        let problem = problem_from_aeon(aeon)?;
        let target = target_map(&problem, &target_values);
        let result = enumerate_maximal_trap_spaces(
            problem,
            &target,
            &MaximalTrapSpacesOptions {
                encoding,
                include_target,
                ..Default::default()
            },
        )?;
        let problem = problem_from_aeon(aeon)?;
        let actual = result_set(&problem, &result);
        assert_eq!(
            actual, expected,
            "encoding `{encoding:?}`, include_target={include_target}"
        );
        assert_eq!(
            result.len(),
            actual.len(),
            "duplicate spaces for encoding `{encoding:?}`"
        );
    }
    Ok(expected)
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

/// Check [`mk_not_trap_space_formula`] against exhaustive evaluation for every assignment of
/// the variables to `{0, 1, *}`.
fn check_not_trap_formula(
    problem: InferenceProblem,
    tables: &BTreeMap<VariableId, Vec<bool>>,
    fully_specified: bool,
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

    for assignment in all_assignments(&variables) {
        let solver = z3::Solver::new();
        pin_network(&solver, &encoder, &regulator_map, tables);
        solver.assert(mk_not_trap_space_formula(&encoder, &assignment));
        let result = solver.check();
        assert!(
            matches!(result, z3::SatResult::Sat | z3::SatResult::Unsat),
            "the query must be decided, got {result:?}"
        );
        let formula_says_not_trap = matches!(result, z3::SatResult::Sat);
        let expected_not_trap = !expected_is_trap_space(&regulator_map, tables, &assignment);
        assert_eq!(
            formula_says_not_trap, expected_not_trap,
            "assignment {assignment:?} (fully_specified={fully_specified})"
        );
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
    check_not_trap_formula(problem, &tables, false)
}

/// The `¬TrapSpace(X)` helper agrees with exhaustive evaluation for a small fully specified
/// network (again covering arity 0, fixed outputs, and mixed fixed/`*` inputs).
#[test]
fn not_trap_formula_matches_fully_specified_network() -> Result<(), anyhow::Error> {
    let aeon = "a -?? b\na -?? c\nb -?? c\n$a: 1\n$b: !a\n$c: (a & b)\n";
    let problem = problem_from_aeon(aeon)?;
    let tables = fully_specified_tables(aeon, &problem)?;
    check_not_trap_formula(problem, &tables, true)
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

    // Excluding the target: maximality is assessed among proper subspaces of the target.
    check_target_excluding(aeon, &[("a", SpaceValue::Zero), ("b", SpaceValue::Any)])?;
    let expected = check_target_excluding(aeon, &[("a", SpaceValue::Any), ("b", SpaceValue::Any)])?;
    assert!(!expected.contains(&vec![SpaceValue::Any, SpaceValue::Any]));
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
    let expected = oracle.maximal_trap_spaces(&target_values);
    assert!(expected.len() > 1, "the test requires several spaces");

    let options = MaximalTrapSpacesOptions {
        encoding: MONOTONICITY_ENCODINGS[0],
        ..Default::default()
    };

    // Streaming callback reports every expected space exactly once.
    let problem = problem_from_aeon(aeon)?;
    let target = target_map(&problem, &target_values);
    let variables = problem.variables().collect::<Vec<_>>();
    let mut streamed = Vec::new();
    let count = for_each_maximal_trap_space(problem, &target, &options, |space| {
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
        let problem = problem_from_aeon(aeon)?;
        let target = target_map(&problem, &target_values);
        let mut calls = 0;
        let count = for_each_maximal_trap_space(
            problem,
            &target,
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

        let problem = problem_from_aeon(aeon)?;
        let target = target_map(&problem, &target_values);
        let result = enumerate_maximal_trap_spaces(
            problem,
            &target,
            &MaximalTrapSpacesOptions {
                max_solutions: Some(limit),
                ..options.clone()
            },
        )?;
        assert_eq!(result.len(), count, "limit {limit}");
    }

    // Callback errors stop the enumeration and are propagated.
    let problem = problem_from_aeon(aeon)?;
    let target = target_map(&problem, &target_values);
    let error = for_each_maximal_trap_space(problem, &target, &options, |_| {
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

/// If the target assigns `*` to every variable, the universal space is the only maximal trap
/// space of every network (and it is always a trap space).
#[test]
fn all_star_target_reports_only_the_universal_space() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\na -?? b\nb -?? a\nb -?? b\n";
    for encoding in MONOTONICITY_ENCODINGS {
        let problem = problem_from_aeon(aeon)?;
        let variables = problem.variables().collect::<Vec<_>>();
        let target = variables
            .iter()
            .map(|variable| (*variable, SpaceValue::Any))
            .collect::<BTreeMap<_, _>>();
        let result = enumerate_maximal_trap_spaces(
            problem,
            &target,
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

/// With all variables fixed, the target is the only candidate. Including it reports it when
/// some valid network makes it a trap space; excluding it reports nothing.
#[test]
fn excluding_target_with_no_free_variables_returns_empty() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\nb -?? b\n";
    for encoding in MONOTONICITY_ENCODINGS {
        let problem = problem_from_aeon(aeon)?;
        let a = problem.find_variable("a").expect("`a` exists");
        let b = problem.find_variable("b").expect("`b` exists");
        let target = BTreeMap::from([(a, SpaceValue::Zero), (b, SpaceValue::Zero)]);
        let including = enumerate_maximal_trap_spaces(
            problem,
            &target,
            &MaximalTrapSpacesOptions {
                encoding,
                include_target: true,
                ..Default::default()
            },
        )?;
        assert_eq!(including.len(), 1, "encoding `{encoding:?}`");
        assert_eq!(including[0], target, "encoding `{encoding:?}`");

        let problem = problem_from_aeon(aeon)?;
        let excluding = enumerate_maximal_trap_spaces(
            problem,
            &target,
            &MaximalTrapSpacesOptions {
                encoding,
                include_target: false,
                ..Default::default()
            },
        )?;
        assert!(
            excluding.is_empty(),
            "encoding `{encoding:?}`: {excluding:?}"
        );
    }
    Ok(())
}

/// The internal candidate space name is chosen so that it does not clash with a declared space
/// or with its bound states.
#[test]
fn candidate_space_name_avoids_clashes() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\nb -?? b\n";
    let mut problem = problem_from_aeon(aeon)?;
    problem.declare_state("__maximal_trap_space__high");
    problem.declare_space("__maximal_trap_space_1")?;
    let target = problem
        .variables()
        .map(|variable| (variable, SpaceValue::Any))
        .collect::<BTreeMap<_, _>>();
    let result =
        enumerate_maximal_trap_spaces(problem, &target, &MaximalTrapSpacesOptions::default())?;
    assert_eq!(result.len(), 1);
    assert!(result[0].values().all(|value| *value == SpaceValue::Any));
    Ok(())
}

/// An UNSAT inference problem returns an empty result, not an error. Both an unsatisfiable
/// solver constraint and a failing sidecar check are covered.
#[test]
fn unsat_problem_returns_empty_result() -> Result<(), anyhow::Error> {
    let models = [
        // `f_a = 0`, so `a = 1` cannot be a trap space.
        "a -?? a\n$a: 0\n\
         #! space : declare : impossible\n\
         #! comparison : equal : `#impossible/a` : 1 :\n\
         #! space : trap_space : impossible :\n",
        // The fully specified function breaks the declared monotonicity; sidecars fail.
        "a -> out\nb -| out\n$out: a & b\n",
    ];
    for aeon in models {
        for encoding in MONOTONICITY_ENCODINGS {
            let problem = problem_from_aeon(aeon)?;
            let target = problem
                .variables()
                .map(|variable| (variable, SpaceValue::Any))
                .collect::<BTreeMap<_, _>>();
            let result = enumerate_maximal_trap_spaces(
                problem,
                &target,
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

/// Missing, foreign, and non-Boolean targets are rejected with clear errors.
#[test]
fn invalid_targets_are_rejected() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\nb -?? b\n";
    let options = MaximalTrapSpacesOptions::default();

    // Missing a variable.
    let problem = problem_from_aeon(aeon)?;
    let a = problem.find_variable("a").expect("`a` exists");
    let incomplete = BTreeMap::from([(a, SpaceValue::Any)]);
    let error = enumerate_maximal_trap_spaces(problem, &incomplete, &options)
        .expect_err("an incomplete target must be rejected");
    assert!(
        error
            .to_string()
            .contains("does not assign a value to variable `b`"),
        "{error}"
    );

    // A variable that is not part of the inference problem.
    let problem = problem_from_aeon(aeon)?;
    let a = problem.find_variable("a").expect("`a` exists");
    let b = problem.find_variable("b").expect("`b` exists");
    let foreign_problem = problem_from_aeon("x -?? x\ny -?? y\nz -?? z\n")?;
    let foreign = foreign_problem.find_variable("z").expect("`z` exists");
    let target = BTreeMap::from([
        (a, SpaceValue::Any),
        (b, SpaceValue::Any),
        (foreign, SpaceValue::Any),
    ]);
    let error = enumerate_maximal_trap_spaces(problem, &target, &options)
        .expect_err("a target with a foreign variable must be rejected");
    assert!(
        error
            .to_string()
            .contains("not part of the inference problem"),
        "{error}"
    );

    // A non-Boolean model is rejected by the existing space validation.
    let mut problem = InferenceProblem::new();
    let variable = problem.declare_variable("x", (0, 2));
    let target = BTreeMap::from([(variable, SpaceValue::Any)]);
    let error = enumerate_maximal_trap_spaces(problem, &target, &options)
        .expect_err("a non-Boolean model must be rejected");
    assert!(error.to_string().contains("Boolean"), "{error}");
    Ok(())
}

/// Soft constraints (ordinary or `all_fixed_points` properties) and declared perturbations are
/// rejected explicitly.
#[test]
fn rejects_soft_constraints_and_perturbations() -> Result<(), anyhow::Error> {
    let aeon = "a -?? a\nb -?? b\n";
    let options = MaximalTrapSpacesOptions::default();
    let build_problem =
        || -> Result<(InferenceProblem, BTreeMap<VariableId, SpaceValue>), anyhow::Error> {
            let problem = problem_from_aeon(aeon)?;
            let target = problem
                .variables()
                .map(|variable| (variable, SpaceValue::Any))
                .collect::<BTreeMap<_, _>>();
            Ok((problem, target))
        };

    // An ordinary soft constraint is rejected rather than silently treated as hard.
    let (mut problem, target) = build_problem()?;
    assert!(problem.declare_state("s"));
    problem.assert_constraint(SoftConstraint::with_weight(
        StateIsFixedPoint::new("s"),
        BigRational::one(),
    ))?;
    let error = enumerate_maximal_trap_spaces(problem, &target, &options)
        .expect_err("soft constraints must be rejected");
    assert!(error.to_string().contains("soft"), "{error}");

    // A soft `all_fixed_points` property is rejected as well.
    let soft_model = include_str!("../../../data/example_simple/all-fixed-points-soft.aeon");
    let problem = problem_from_aeon_with(soft_model, true)?;
    let target = problem
        .variables()
        .map(|variable| (variable, SpaceValue::Any))
        .collect::<BTreeMap<_, _>>();
    let error = enumerate_maximal_trap_spaces(problem, &target, &options)
        .expect_err("soft `all_fixed_points` properties must be rejected");
    assert!(error.to_string().contains("soft"), "{error}");

    // A declared perturbation is rejected until perturbation support exists.
    let (mut problem, target) = build_problem()?;
    problem.declare_perturbation("p", BTreeMap::new())?;
    let error = enumerate_maximal_trap_spaces(problem, &target, &options)
        .expect_err("perturbations must be rejected");
    assert!(error.to_string().contains("perturbation"), "{error}");
    Ok(())
}

/// A level can be UNSAT while a later level is SAT: target `a=0, b=*` is not a trap space of the
/// fully specified network (`f_a = b`), so level `k=0` is UNSAT; at `k=1`, fixing `b=0` yields
/// the trap space `a=0, b=0`.
#[test]
fn intermediate_unsat_level_continues_to_later_levels() -> Result<(), anyhow::Error> {
    let aeon = "b -?? a\nb -?? b\n$a: b\n$b: 0\n";
    for encoding in MONOTONICITY_ENCODINGS {
        let problem = problem_from_aeon(aeon)?;
        let a = problem.find_variable("a").expect("`a` exists");
        let b = problem.find_variable("b").expect("`b` exists");
        let target = BTreeMap::from([(a, SpaceValue::Zero), (b, SpaceValue::Any)]);
        let result = enumerate_maximal_trap_spaces(
            problem,
            &target,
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
        without_property.maximal_trap_spaces(&[SpaceValue::Zero, SpaceValue::Any]);
    assert_ne!(
        expected, expected_without,
        "the hard property must affect the enumerated spaces"
    );
    Ok(())
}
