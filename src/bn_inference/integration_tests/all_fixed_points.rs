//! `all_fixed_points` properties: parsing, and CEGAR checked by an independent oracle that
//! evaluates every state of each reported network explicitly.

use crate::bn_inference::constraints::{AllFixedPoints, CmpOp, ComparedValue, ValueComparison};
use crate::bn_inference::integration_tests::{
    MONOTONICITY_ENCODINGS, prepare_exact_solver_with, prepare_solver_for_enumeration_with,
    problem_from_aeon, problem_from_aeon_with,
};
use crate::bn_inference::{
    BlockingAtom, Encoder, EnumerationOptions, InferenceProblem, PerturbedElement, ProblemEncoder,
};
use crate::smt_solver::extensions::all_fixed_points_cegar::AllFixedPointsCegarExtension;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use crate::smt_solver::{SoftConstraintStrategy, Solver};
use biodivine_lib_param_bn::VariableId;
use itertools::Itertools;
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;
use z3::Model;

/// An explicit network: the table of each update function (regulator values -> output).
type Network = BTreeMap<VariableId, BTreeMap<Vec<u32>, u32>>;
/// A decoded perturbation: the value of each listed element (`None` = unperturbed candidate).
type Perturbation = BTreeMap<PerturbedElement, Option<u32>>;
/// A decoded solution: the network and the value of every perturbation.
type Solution = (Network, BTreeMap<String, Perturbation>);

/// All points of the product of the given domains.
fn points(domains: &[(u32, u32)]) -> Vec<Vec<u32>> {
    if domains.is_empty() {
        return vec![Vec::new()]; // A source variable has one (empty) input.
    }
    domains
        .iter()
        .map(|(min, max)| *min..=*max)
        .multi_cartesian_product()
        .collect()
}

/// The update of `variable` in `state` (indexed by variable), under `perturbation`.
fn update(
    problem: &InferenceProblem,
    network: &Network,
    perturbation: Option<&Perturbation>,
    variable: VariableId,
    state: &[u32],
) -> u32 {
    let lookup = |element| {
        perturbation
            .and_then(|it| it.get(&element))
            .copied()
            .flatten()
    };
    if let Some(value) = lookup(PerturbedElement::Variable(variable)) {
        return value;
    }
    let args = problem[variable]
        .regulators_iter()
        .map(|regulator| {
            lookup(PerturbedElement::Regulation {
                regulator,
                target: variable,
            })
            .unwrap_or(state[regulator.to_index()])
        })
        .collect::<Vec<_>>();
    network[&variable][&args]
}

/// The `all_fixed_points` properties of the problem, with their perturbation names.
fn properties(problem: &InferenceProblem) -> Vec<(&AllFixedPoints, Option<&str>)> {
    problem
        .constraints()
        .filter_map(|(c, p)| {
            c.downcast_ref::<AllFixedPoints>()
                .map(|c| (c, p.as_deref()))
        })
        .collect()
}

/// The number of fixed points of the solution (under the property's perturbation) that violate
/// `property`.
fn count_violating_fixed_points(
    problem: &InferenceProblem,
    (network, perturbations): &Solution,
    property: &AllFixedPoints,
    perturbation: Option<&str>,
) -> usize {
    let perturbation = perturbation.map(|name| &perturbations[name]);
    let domains = problem.variables().map(|v| problem[v].domain).collect_vec();
    points(&domains)
        .iter()
        .filter(|state| {
            let update = |var| update(problem, network, perturbation, var, state);
            if !problem
                .variables()
                .all(|var| update(var) == state[var.to_index()])
            {
                return false; // Not a fixed point.
            }
            // Operands are constants or variables of the counterexample state (`$X` is `X`).
            let value = |operand: &ComparedValue| match operand {
                ComparedValue::Constant(value) => *value,
                ComparedValue::VariableInState(_, var) => state[var.to_index()],
                ComparedValue::UpdateFunctionOutputInState(..) => {
                    unreachable!("`all_fixed_points` operands are read as values")
                }
            };
            let holds = |comparisons: &[ValueComparison]| {
                comparisons.iter().all(|c| {
                    let (l, r) = (value(&c.left), value(&c.right));
                    match c.op {
                        CmpOp::Less => l < r,
                        CmpOp::LessEqual => l <= r,
                        CmpOp::Equal => l == r,
                        CmpOp::NotEqual => l != r,
                        CmpOp::GreaterEqual => l >= r,
                        CmpOp::Greater => l > r,
                    }
                })
            };
            holds(property.when()) && !holds(property.then())
        })
        .count()
}

/// The number of violating fixed points of the solution, per property.
fn violation_counts(problem: &InferenceProblem, solution: &Solution) -> Vec<usize> {
    properties(problem)
        .into_iter()
        .map(|(property, perturbation)| {
            count_violating_fixed_points(problem, solution, property, perturbation)
        })
        .collect()
}

/// Decode the network and perturbations of a solution.
fn decode(
    encoder: &ProblemEncoder,
    solver: &Solver,
    model: &Model,
) -> Result<Solution, anyhow::Error> {
    let problem = &encoder.problem;
    let variables = problem.variables().collect_vec();
    let functions = encoder.decode_update_functions(&variables, solver, model)?;
    let network = functions
        .into_iter()
        .map(|(var, function)| {
            let table = points(&problem.regulator_domains(var))
                .into_iter()
                .map(|args| {
                    let value = function.evaluate(&args);
                    (args, value)
                })
                .collect();
            (var, table)
        })
        .collect();
    let perturbations = problem
        .perturbations()
        .map(|name| {
            let decoded = encoder.decode_perturbation(&name, model);
            (name, decoded)
        })
        .collect();
    Ok((network, perturbations))
}

/// Enumerate up to `limit` solutions of `model` (read with weights; unique in functions and
/// perturbations) and check each one: CEGAR checked exactly the network the CLI reports, and
/// every hard property holds (oracle).
fn solve_checked(
    model: &str,
    encoding: MonotonicityEncoding,
    strategy: SoftConstraintStrategy,
    max_cex_per_prop_per_round: usize,
    limit: usize,
) -> Result<(ProblemEncoder, Solver, Vec<Solution>), anyhow::Error> {
    let projection = [
        BlockingAtom::from_str("$*")?,
        BlockingAtom::from_str("@*/*")?,
    ];
    let problem = problem_from_aeon_with(model, true)?;
    let (encoder, mut solver) =
        prepare_solver_for_enumeration_with(problem, true, encoding, &projection, strategy)?;
    if let Some(extension) = solver.find_extension_mut::<AllFixedPointsCegarExtension>() {
        extension.set_max_cex_per_prop_per_round(max_cex_per_prop_per_round);
    }
    let mut solutions = Vec::new();
    while solutions.len() < limit
        && let Some(model) = solver.check()?
    {
        let solution = decode(&encoder, &solver, &model)?;
        if let Some(extension) = solver.find_extension::<AllFixedPointsCegarExtension>() {
            let checked = extension.decode_candidate(&model)?;
            for var in encoder.problem.variables() {
                let Some(declaration) = encoder.update_function(var).as_uninterpreted() else {
                    continue;
                };
                let function = &checked[&declaration.name()];
                for (args, value) in &solution.0[&var] {
                    anyhow::ensure!(
                        function.evaluate(args) == *value,
                        "CEGAR and the CLI decode `{var:?}` differently at {args:?}"
                    );
                }
            }
        }
        let violations = violation_counts(&encoder.problem, &solution);
        let hard_hold = properties(&encoder.problem)
            .iter()
            .zip(&violations)
            .all(|((property, _), count)| property.soft().is_some() || *count == 0);
        anyhow::ensure!(
            hard_hold,
            "a solution violates a hard property: {solution:?}"
        );
        solutions.push(solution);
    }
    Ok((encoder, solver, solutions))
}

// Hard properties under every encoding, with caps 1 and 1000: every solution passes the oracle,
// and all runs agree on SAT.
#[test]
fn cegar_solutions() -> Result<(), anyhow::Error> {
    let multivalued = |then: &str| {
        format!(
            "a -?? a\n#! variable : a : max_value : 2\n#! state : declare : s\n\
             #! state : fixed_point : s :\n#! comparison : equal : `s/a` : `2` :\n\
             #! all_fixed_points : p : then : equal : `$a` : `{then}` :\n"
        )
    };
    let models = [
        // A fixed variable perturbation: with `a = 1`, every fixed point must have `b = 1`.
        (
            "a -?? a\na -> b\nb -?? b\n\
             #! perturbation : declare : p\n\
             #! perturbation : p : must : variable : a : 1\n\
             #! perturbed : p : all_fixed_points : q : then : equal : `b` : `1` :\n"
                .to_string(),
            true,
        ),
        // A candidate with an inferred value, and a `when` / `$X` property.
        (
            "a -| b\nb -?? b\n\
             #! perturbation : declare : p\n\
             #! perturbation : p : may : variable : a : ?\n\
             #! perturbed : p : all_fixed_points : q : when : equal : `a` : `1` :\n\
             #! perturbed : p : all_fixed_points : q : then : not_equal : `$b` : `1` :\n"
                .to_string(),
            true,
        ),
        // A regulation perturbation next to a wild-type property.
        (
            "a -?? b\nb -? a\n\
             #! perturbation : declare : p\n\
             #! perturbation : p : must : regulation : a : b : 0\n\
             #! perturbed : p : all_fixed_points : q : then : equal : `b` : `0` :\n\
             #! all_fixed_points : r : then : equal : `a` : `b` :\n"
                .to_string(),
            true,
        ),
        // A source variable (zero-arity function).
        (
            "a ->? b\nb -?? b\n#! all_fixed_points : p : then : equal : `a` : `0` :\n".to_string(),
            true,
        ),
        // A fully specified function next to an uninterpreted one.
        (
            "a ->? b\nb -| a\nb -?? b\n$a: !b\n\
             #! all_fixed_points : p : when : equal : `a` : `1` :\n\
             #! all_fixed_points : p : then : equal : `b` : `1` :\n"
                .to_string(),
            true,
        ),
        // Multivalued, with `$a` against a constant: `a = 2` is the only admissible fixed point.
        (multivalued("2"), true),
        (multivalued("1"), false),
    ];
    for (model, expected) in models {
        for encoding in MONOTONICITY_ENCODINGS {
            for cap in [1, 1000] {
                let (_, _, solutions) =
                    solve_checked(&model, encoding, SoftConstraintStrategy::HARD, cap, 500)
                        .map_err(|err| {
                            anyhow::anyhow!("{err} ({encoding:?}, cap {cap}):\n{model}")
                        })?;
                assert_eq!(
                    !solutions.is_empty(),
                    expected,
                    "{encoding:?}, cap {cap}:\n{model}"
                );
            }
        }
    }
    Ok(())
}

// Parsing: `when` is optional, `perturbed` properties are read, comparisons accept constants,
// `X`, and `$X`, property-level soft metadata is read, and the important mistakes are rejected.
#[test]
fn parse_all_fixed_points() -> Result<(), anyhow::Error> {
    let base = "a -?? a\na -?? b\n#! perturbation : declare : p\n#! perturbation : p : must : variable : a : 1\n";
    let problem = problem_from_aeon(&format!(
        "{base}#! all_fixed_points : x : when : equal : `a` : `1` :\n\
         #! all_fixed_points : x : then : not_equal : `$b` : `a` :\n\
         #! perturbed : p : all_fixed_points : y : then : equal : `b` : `1` :\n"
    ))?;
    let parsed = properties(&problem)
        .into_iter()
        .map(|(c, p)| (c.name(), c.when().len(), c.then().len(), p))
        .collect_vec();
    assert_eq!(parsed, vec![("x", 1, 1, None), ("y", 0, 1, Some("p"))]);

    // Property-level soft metadata (read with weights): the defaults are class 0 and weight 1.
    for (metadata, soft) in [("weight : 3", (0, 3)), ("priority_class : 2", (2, 1))] {
        let problem = problem_from_aeon_with(
            &format!(
                "{base}#! all_fixed_points : x : then : equal : `b` : `1` :\n#! all_fixed_points : x : {metadata}\n"
            ),
            true,
        )?;
        let expected = (soft.0, BigRational::from_integer(soft.1.into()));
        assert_eq!(
            properties(&problem)[0].0.soft(),
            Some(&expected),
            "{metadata}"
        );
    }

    // Errors that guard real mistakes: an incomplete line (would be dropped silently), a state
    // in an operand, a non-positive weight, and per-`then` weights (not supported).
    let cases = [
        (
            "#! all_fixed_points : x : when : equal : `a`\n",
            false,
            "Malformed",
        ),
        (
            "#! all_fixed_points : x : then : equal : `s/b` : `1` :\n",
            false,
            "no state",
        ),
        ("#! all_fixed_points : x : weight : 0\n", true, "positive"),
        (
            "#! all_fixed_points : x : then : equal : `a` : `1` : weight : 1\n",
            true,
            "not supported",
        ),
    ];
    for (annotations, weights, message) in cases {
        let model =
            format!("{base}#! all_fixed_points : x : then : equal : `b` : `1` :\n{annotations}");
        let Err(error) = problem_from_aeon_with(&model, weights) else {
            panic!("`{annotations}`: expected an error");
        };
        assert!(
            error.to_string().contains(message),
            "`{annotations}`: {error}"
        );
    }

    // Without weights, all soft metadata is ignored (the property is hard).
    let problem = problem_from_aeon(&format!(
        "{base}#! all_fixed_points : x : then : equal : `b` : `1` : weight : 1\n#! all_fixed_points : x : weight : 1\n"
    ))?;
    assert_eq!(properties(&problem)[0].0.soft(), None);
    Ok(())
}

/// The fixture `all-fixed-points-soft.aeon`: `s` is a fixed point with `a = 0`, so the soft
/// property costs 3 per fixed point `0b`, i.e., per fixed point of `f_b` (at least one).
const SOFT_MODEL: &str = include_str!("../../../data/example_simple/all-fixed-points-soft.aeon");

// Soft properties: the optimum has the minimal number of violating fixed points (oracle); `HARD`
// makes the property hard (UNSAT here); `IGNORED` runs CEGAR without enforcing the lemmas (SAT).
// A class-0 property beats a class-1 ordinary soft constraint that wants the fixed point `s` to
// have `a = 1`: class 0 only comes from the property (its lemmas are asserted while solving), so
// this checks that its Z3 objective is still created first. `%soft` is rejected.
#[test]
fn soft_properties() -> Result<(), anyhow::Error> {
    let priorities = r#"
        a -?? a
        #! state : declare : s
        #! state : fixed_point : s :
        #! comparison : equal : `s/a` : `1` : priority_class : 1
        #! all_fixed_points : p : then : equal : `a` : `0` :
        #! all_fixed_points : p : priority_class : 0
    "#;
    for encoding in MONOTONICITY_ENCODINGS {
        let first = |model, strategy| -> Result<Option<Vec<usize>>, anyhow::Error> {
            let (encoder, _, solutions) = solve_checked(model, encoding, strategy, 1000, 1)?;
            Ok(solutions
                .first()
                .map(|it| violation_counts(&encoder.problem, it)))
        };
        let enforced = SoftConstraintStrategy::ENFORCED;
        assert_eq!(first(SOFT_MODEL, enforced)?, Some(vec![1]), "{encoding:?}");
        assert_eq!(first(SOFT_MODEL, SoftConstraintStrategy::HARD)?, None);
        assert!(first(SOFT_MODEL, SoftConstraintStrategy::IGNORED)?.is_some());
        assert_eq!(first(priorities, enforced)?, Some(vec![0]), "{encoding:?}");
    }

    let options = EnumerationOptions {
        projection: vec![BlockingAtom::from_str("%soft")?],
        ..Default::default()
    };
    let problem = problem_from_aeon_with(SOFT_MODEL, true)?;
    let Err(error) = prepare_exact_solver_with(
        problem,
        true,
        MonotonicityEncoding::InstantiatedLazy,
        Some(&options),
        SoftConstraintStrategy::ENFORCED,
    ) else {
        panic!("`%soft` with a soft property must be rejected");
    };
    assert!(error.to_string().contains("`%soft`"), "{error}");
    Ok(())
}

// A fixed point violating several properties of one perturbation gets one hard lemma if one of
// them is hard, otherwise one soft lemma per priority class with the summed weight of the violated
// properties of that class.
#[test]
fn shared_counterexamples() -> Result<(), anyhow::Error> {
    // `SOFT_MODEL` (`a_on`, weight 3) plus `a_on2` with the given metadata, violated by the same
    // fixed points, and the expected `(class, weight)` of the soft lemmas. With separate lemmas
    // per property, class 0 of the first case would have weights 3 and 2, not 5.
    let cases = [
        ("weight : 2", vec![(0, 5)]),
        ("priority_class : 1", vec![(0, 3), (1, 1)]),
    ];
    // A hard and a soft property violated by the same fixed points: only hard lemmas.
    let mixed = r#"
        a -?? a
        #! all_fixed_points : hard : then : equal : `a` : `1` :
        #! all_fixed_points : soft : then : equal : `a` : `1` :
        #! all_fixed_points : soft : weight : 2
    "#;
    for encoding in MONOTONICITY_ENCODINGS {
        for (metadata, expected) in &cases {
            let model = format!(
                "{SOFT_MODEL}#! all_fixed_points : a_on2 : then : equal : `a` : `1` :\n#! all_fixed_points : a_on2 : {metadata}\n"
            );
            let (encoder, solver, solutions) =
                solve_checked(&model, encoding, SoftConstraintStrategy::ENFORCED, 1000, 1)?;
            let counts = violation_counts(&encoder.problem, &solutions[0]);
            assert_eq!(counts, vec![1, 1], "{encoding:?}, {metadata}");
            let weights = soft_lemma_weights(&solver);
            let expected = expected
                .iter()
                .map(|(class, weight)| (*class, BigRational::from_integer((*weight).into())))
                .collect::<BTreeSet<_>>();
            assert_eq!(weights, expected, "{encoding:?}, {metadata}");
        }

        let (encoder, solver, solutions) =
            solve_checked(mixed, encoding, SoftConstraintStrategy::ENFORCED, 1000, 1)?;
        let counts = violation_counts(&encoder.problem, &solutions[0]);
        assert_eq!(counts, vec![0, 0], "{encoding:?}");
        assert!(soft_lemma_weights(&solver).is_empty(), "{encoding:?}");
    }
    Ok(())
}

/// The distinct `(class, weight)` of the soft assertions of `solver`, without the zero-weight
/// class placeholders.
fn soft_lemma_weights(solver: &Solver) -> BTreeSet<(u32, BigRational)> {
    solver
        .soft_constraints()
        .filter(|(_, _, weight)| !weight.is_zero())
        .map(|(_, class, weight)| (*class, weight.clone()))
        .collect()
}
