//! `all_fixed_points` properties: parsing, and CEGAR enforcement checked by an independent
//! oracle that evaluates every state of each reported network explicitly.

use crate::bn_inference::constraints::{AllFixedPoints, CmpOp, ComparedValue, ValueComparison};
use crate::bn_inference::integration_tests::{
    MONOTONICITY_ENCODINGS, prepare_solver_for_enumeration_with, prepare_solver_for_exact,
    problem_from_aeon, problem_from_aeon_with,
};
use crate::bn_inference::{
    BlockingAtom, Encoder, InferenceProblem, PerturbedElement, ProblemEncoder,
};
use crate::smt_solver::extensions::all_fixed_points_cegar::AllFixedPointsCegarExtension;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use crate::smt_solver::{SoftConstraintStrategy, Solver};
use biodivine_lib_param_bn::VariableId;
use itertools::Itertools;
use std::collections::BTreeMap;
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

/// The domains of the regulators of `variable` (in argument order).
fn regulator_domains(problem: &InferenceProblem, variable: VariableId) -> Vec<(u32, u32)> {
    problem[variable]
        .regulators_iter()
        .map(|reg| problem[reg].domain)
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

/// Whether `network` (with the given `perturbations`) satisfies every `all_fixed_points`
/// property of the problem.
fn satisfies_all_fixed_points(
    problem: &InferenceProblem,
    network: &Network,
    perturbations: &BTreeMap<String, Perturbation>,
) -> bool {
    let domains = problem.variables().map(|v| problem[v].domain).collect_vec();
    let states = points(&domains);
    problem.constraints().all(|(constraint, perturbation)| {
        let Some(property) = constraint.downcast_ref::<AllFixedPoints>() else {
            return true;
        };
        let perturbation = perturbation.as_ref().map(|name| &perturbations[name]);
        states.iter().all(|state| {
            let update = |var| update(problem, network, perturbation, var, state);
            if !problem
                .variables()
                .all(|var| update(var) == state[var.to_index()])
            {
                return true; // Not a fixed point.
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
            !holds(property.when()) || holds(property.then())
        })
    })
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
            let table = points(&regulator_domains(problem, var))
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

/// Enumerate the solutions (up to `limit`, unique in functions and perturbations), check each one
/// with the oracle and against the network CEGAR checked, and return them decoded.
fn enumerate_checked(
    problem: InferenceProblem,
    encoding: MonotonicityEncoding,
    strategy: SoftConstraintStrategy,
    max_cex_per_prop_per_round: usize,
    limit: usize,
) -> Result<Vec<Solution>, anyhow::Error> {
    let projection = [
        BlockingAtom::from_str("$*")?,
        BlockingAtom::from_str("@*/*")?,
    ];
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
            // CEGAR must check exactly the network that is reported.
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
        anyhow::ensure!(
            satisfies_all_fixed_points(&encoder.problem, &solution.0, &solution.1),
            "a reported solution violates a property: {solution:?}"
        );
        solutions.push(solution);
    }
    Ok(solutions)
}

/// Enumerate `model` (read without weights) under every monotonicity encoding, also when only
/// one counterexample is refined per round, checking every solution (see [`enumerate_checked`]).
/// All runs must agree on whether `model` is SAT; returns that.
fn check_all_encodings(model: &str) -> Result<bool, anyhow::Error> {
    let mut sat = None;
    for encoding in MONOTONICITY_ENCODINGS {
        for cap in [1, 1000] {
            let context = format!("{encoding:?}, cap {cap}, model:\n{model}");
            let problem = problem_from_aeon(model)?;
            let solutions =
                enumerate_checked(problem, encoding, SoftConstraintStrategy::HARD, cap, 500)
                    .map_err(|err| anyhow::anyhow!("{err} ({context})"))?;
            let found = !solutions.is_empty();
            anyhow::ensure!(
                *sat.get_or_insert(found) == found,
                "runs disagree on SAT ({context})"
            );
        }
    }
    Ok(sat.unwrap_or_default())
}

// Perturbations of every kind, with monotone and essential regulations: every solution is
// checked, and all are SAT.
#[test]
fn cegar_solutions_with_perturbations() -> Result<(), anyhow::Error> {
    let models = [
        // A fixed variable perturbation: with `a = 1`, every fixed point must have `b = 1`.
        "a -?? a\na -> b\nb -?? b\n\
         #! perturbation : declare : p\n\
         #! perturbation : p : must : variable : a : 1\n\
         #! perturbed : p : all_fixed_points : q : then : equal : `b` : `1` :\n",
        // A candidate with an inferred value, and a `when` / `$X` property.
        "a -| b\nb -?? b\n\
         #! perturbation : declare : p\n\
         #! perturbation : p : may : variable : a : ?\n\
         #! perturbed : p : all_fixed_points : q : when : equal : `a` : `1` :\n\
         #! perturbed : p : all_fixed_points : q : then : not_equal : `$b` : `1` :\n",
        // A regulation perturbation next to a wild-type property.
        "a -?? b\nb -? a\n\
         #! perturbation : declare : p\n\
         #! perturbation : p : must : regulation : a : b : 0\n\
         #! perturbed : p : all_fixed_points : q : then : equal : `b` : `0` :\n\
         #! all_fixed_points : r : then : equal : `a` : `b` :\n",
    ];
    for model in models {
        assert!(check_all_encodings(model)?, "expected SAT:\n{model}");
    }
    Ok(())
}

// A source variable (a zero-arity update function), and a fully specified function next to
// uninterpreted ones. Both are SAT.
#[test]
fn cegar_solutions_with_special_variables() -> Result<(), anyhow::Error> {
    // `a` has no regulators. All fixed points need `a = 0`, so `f_a = 1` requires that `b` has
    // no fixed point for `a = 1`.
    assert!(check_all_encodings(
        "a ->? b\nb -?? b\n#! all_fixed_points : p : then : equal : `a` : `0` :\n",
    )?);
    // `f_a = !b` is fixed, so a fixed point with `a = 1` has `b = 0`; forbidding it constrains
    // `f_b`.
    assert!(check_all_encodings(
        "a ->? b\nb -| a\nb -?? b\n$a: !b\n\
         #! all_fixed_points : p : when : equal : `a` : `1` :\n\
         #! all_fixed_points : p : then : equal : `b` : `1` :\n",
    )?);
    Ok(())
}

// Hard properties hold under every soft-constraint strategy. Here, the soft constraints want the
// fixed point `11`, which the hard property forbids: UNSAT when they are hard, SAT otherwise.
#[test]
fn soft_constraint_strategies() -> Result<(), anyhow::Error> {
    let model = r#"
        a -?? a
        b -?? a
        a -?? b
        #! state : declare : s
        #! state : fixed_point : s : weight : 1
        #! comparison : equal : `s/a` : `1` : weight : 2
        #! comparison : equal : `s/b` : `1` : weight : 1
        #! all_fixed_points : p : when : equal : `a` : `1` :
        #! all_fixed_points : p : then : equal : `b` : `0` :
    "#;
    for encoding in MONOTONICITY_ENCODINGS {
        for (strategy, sat) in [
            (SoftConstraintStrategy::HARD, false),
            (SoftConstraintStrategy::IGNORED, true),
            (SoftConstraintStrategy::ENFORCED, true),
        ] {
            let problem = problem_from_aeon_with(model, true)?;
            let solutions = enumerate_checked(problem, encoding, strategy, 1000, 50)?;
            assert_eq!(!solutions.is_empty(), sat, "{encoding:?}, {strategy:?}");
        }
    }
    Ok(())
}

// A multivalued variable: the only admissible fixed point is `a = 2`. With the state constraint
// `s/a = 2`, every reported function maps `2 -> 2` and has no other fixed point; requiring
// `a = 1` instead is UNSAT. The property uses `$a`, which must also work against `0` / `1`.
#[test]
fn multivalued_fixed_points() -> Result<(), anyhow::Error> {
    let model = |then: &str| {
        format!(
            r#"
            a -?? a
            #! variable : a : max_value : 2
            #! state : declare : s
            #! state : fixed_point : s :
            #! comparison : equal : `s/a` : `2` :
            #! all_fixed_points : p : then : equal : `$a` : `{then}` :
            "#
        )
    };
    for encoding in MONOTONICITY_ENCODINGS {
        let sat = problem_from_aeon(&model("2"))?;
        let solutions = enumerate_checked(sat, encoding, SoftConstraintStrategy::HARD, 1000, 100)?;
        assert!(!solutions.is_empty());
        for (network, _) in &solutions {
            let table = network.values().next().unwrap();
            assert_eq!(table[&vec![2]], 2);
            assert_ne!(table[&vec![0]], 0);
            assert_ne!(table[&vec![1]], 1);
        }
        let (_, mut solver) =
            prepare_solver_for_exact(problem_from_aeon(&model("1"))?, true, encoding)?;
        assert!(solver.check()?.is_none(), "{encoding:?}");
    }
    Ok(())
}

// Parsing: `when` is optional, `perturbed` properties are read, comparisons accept constants,
// `X`, and `$X`, and the important mistakes are rejected.
#[test]
fn parse_all_fixed_points() -> Result<(), anyhow::Error> {
    let base = "a -?? a\na -?? b\n#! perturbation : declare : p\n#! perturbation : p : must : variable : a : 1\n";
    let problem = problem_from_aeon(&format!(
        "{base}#! all_fixed_points : x : when : equal : `a` : `1` :\n\
         #! all_fixed_points : x : then : not_equal : `$b` : `a` :\n\
         #! perturbed : p : all_fixed_points : y : then : equal : `b` : `1` :\n"
    ))?;
    let properties = problem
        .constraints()
        .filter_map(|(c, p)| {
            c.downcast_ref::<AllFixedPoints>().map(|c| {
                (
                    c.name().to_string(),
                    c.when().len(),
                    c.then().len(),
                    p.clone(),
                )
            })
        })
        .collect_vec();
    assert_eq!(
        properties,
        vec![
            ("x".to_string(), 1, 1, None),
            ("y".to_string(), 0, 1, Some("p".to_string()))
        ]
    );

    // Errors that guard real mistakes: an incomplete line (would be dropped silently), a state
    // in an operand, and weights (not supported yet).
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
        (
            "#! all_fixed_points : x : weight : 1\n",
            true,
            "not supported yet",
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

    // Without weights, soft metadata of `then` (and of the property) is ignored.
    problem_from_aeon(&format!(
        "{base}#! all_fixed_points : x : then : equal : `b` : `1` : weight : 1\n#! all_fixed_points : x : weight : 1\n"
    ))?;
    Ok(())
}
