//! Spaces and trap spaces. The main check is exhaustive, on the decoded network (perturbed, for a
//! trap space of a perturbed network): for every space and variable, every input in the space
//! (projected to the regulators) gives an output in the space. The other tests cover variable
//! bindings, projections, and rejected inputs. The legacy JSON annotations (`#! trap`, `#! fix`)
//! are tested in `legacy_annotations.rs`.

use crate::bn_inference::constraints::{SpaceIsTrapSpace, SpaceVariablesBinding};
use crate::bn_inference::integration_tests::{
    for_each_monotonicity_encoding, prepare_solver_for_enumeration, prepare_solver_for_exact,
    problem_from_aeon,
};
use crate::bn_inference::{
    BlockingAtom, Encoder, InferenceProblem, PerturbationEntry, PerturbationMode,
    PerturbationValue, PerturbedElement, ProblemEncoder, SpaceLiteral,
};
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use SpaceLiteral::{Any, One, Zero};
use biodivine_lib_param_bn::RegulatoryGraph;
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;
use z3::Model;

/// A problem with the given regulatory graph, all update functions unknown, and the space `ts`.
fn mk_problem_with_space(graph: &str) -> Result<InferenceProblem, anyhow::Error> {
    let graph = RegulatoryGraph::try_from(graph).map_err(anyhow::Error::msg)?;
    let mut problem = InferenceProblem::from_regulatory_graph(&graph)?;
    problem.declare_space("ts")?;
    Ok(problem)
}

/// The values a literal allows.
fn values(literal: SpaceLiteral) -> Vec<u32> {
    match literal {
        SpaceLiteral::Zero => vec![0],
        SpaceLiteral::One => vec![1],
        SpaceLiteral::Any => vec![0, 1],
    }
}

/// Check that the network decoded from `model` (as the CLI reports it) has every space as a
/// non-empty trap space, of the perturbed network for a space asserted under a perturbation.
///
/// Exhaustive: for every variable `v`, `f_v` is evaluated on every input in the space projected
/// to its regulators, which covers every state of the space. Exponential, so for small models.
/// Under a perturbation, a perturbed regulator reads its decoded value, and a perturbed variable
/// has its decoded value instead of `f_v`.
fn check_trap_spaces(
    encoder: &ProblemEncoder,
    solver: &Solver,
    model: &Model,
) -> Result<(), anyhow::Error> {
    let problem = &encoder.problem;
    let variables = problem.variables().collect::<Vec<_>>();
    let functions = encoder.decode_update_functions(&variables, solver, model)?;
    // The perturbation of each trap space, if any.
    let perturbations = problem
        .constraints()
        .filter_map(|(constraint, perturbation)| {
            let constraint = constraint.downcast_ref::<SpaceIsTrapSpace>()?;
            Some((constraint.space().to_string(), perturbation.clone()))
        })
        .collect::<BTreeMap<_, _>>();
    for space in problem.spaces() {
        // The decoded value of `element` under the perturbation of `space`, if it is perturbed.
        let decoded = match perturbations.get(&space).cloned().flatten() {
            Some(name) => encoder.decode_perturbation(&name, model),
            None => BTreeMap::new(),
        };
        let perturbed = |element| decoded.get(&element).copied().flatten();
        let literals = encoder.decode_space(&space, model);
        anyhow::ensure!(
            literals.values().all(Option::is_some),
            "space `{space}` is empty: {literals:?}"
        );
        let allowed = |var| values(literals[&var].expect("Checked above."));
        for var in problem.variables() {
            if let Some(value) = perturbed(PerturbedElement::Variable(var)) {
                anyhow::ensure!(
                    allowed(var).contains(&value),
                    "space `{space}` is not a trap space: the perturbed value {value} of `{}` is not in it",
                    problem[var].name
                );
                continue;
            }

            // All inputs in the space, projected to the regulators of `var` (a perturbed regulator
            // reads its value).
            let mut inputs = vec![Vec::new()];
            for regulator in problem[var].regulators_iter() {
                let element = PerturbedElement::Regulation {
                    regulator,
                    target: var,
                };
                let values = match perturbed(element) {
                    Some(value) => vec![value],
                    None => allowed(regulator),
                };
                let mut extended = Vec::new();
                for input in &inputs {
                    for value in values.iter().copied() {
                        let mut input: Vec<u32> = input.clone();
                        input.push(value);
                        extended.push(input);
                    }
                }
                inputs = extended;
            }
            for input in inputs {
                let output = functions[&var].evaluate(&input);
                anyhow::ensure!(
                    allowed(var).contains(&output),
                    "space `{space}` is not a trap space: `{}` goes to {output} at {input:?}",
                    problem[var].name
                );
            }
        }
    }
    Ok(())
}

/// Enumerate up to `limit` solutions of `problem` (unique in states and functions) and check
/// each one with [`check_trap_spaces`]. Returns the number of solutions.
///
/// **Important:** The naive check we use is exhaustive, not intended for larger models.
fn solve_checked(
    problem: InferenceProblem,
    encoding: MonotonicityEncoding,
    limit: usize,
) -> Result<usize, anyhow::Error> {
    // Enumerate over all combinations of states and functions
    let projection = [
        BlockingAtom::from_str("*/*")?,
        BlockingAtom::from_str("$*")?,
    ];
    let (encoder, mut solver) =
        prepare_solver_for_enumeration(problem, true, encoding, &projection)?;
    let mut count = 0;
    while count < limit
        && let Some(model) = solver.check()?
    {
        check_trap_spaces(&encoder, &solver, &model)?;
        count += 1;
    }
    Ok(count)
}

/// Test that satisfiable example models in `data/example_trap_space/` pass [`check_trap_spaces`] under
/// every encoding. These cover a variable without regulators and functions without monotone arguments
/// (`simple-trap`), monotone and essential regulations (`two-trap-monotone`), fully specified functions,
/// and trap spaces of perturbed networks (`perturbed-trap`).
#[test]
fn example_models_have_their_trap_spaces() -> Result<(), anyhow::Error> {
    let models = [
        "simple-trap",
        "two-trap-monotone",
        "3v-trap-hierarchy",
        "4v-trap-hierarchy",
        "fully-spec-fp",
        "fully-spec-constraint-combination",
        "perturbed-trap",
        "perturbed-trap-candidate",
    ];
    for name in models {
        let path = format!("data/example_trap_space/{name}.aeon");
        let model = std::fs::read_to_string(&path)?;
        for_each_monotonicity_encoding(|encoding| {
            let count = solve_checked(problem_from_aeon(&model)?, encoding, 5)?;
            anyhow::ensure!(count > 0, "the problem must be satisfiable");
            Ok(())
        })
        .map_err(|err| anyhow::anyhow!("`{name}`: {err}"))?;
    }
    Ok(())
}

/// Test that a trap space without variable value bindings is never empty ([`check_trap_spaces`]),
/// also at a variable without regulators (`a`).
#[test]
fn trap_space_without_bindings() -> Result<(), anyhow::Error> {
    for_each_monotonicity_encoding(|encoding| {
        let mut problem = mk_problem_with_space("a -?? b\nb -?? b\n")?;
        problem.assert_constraint(SpaceIsTrapSpace::new("ts"))?;
        let count = solve_checked(problem, encoding, 5)?;
        anyhow::ensure!(count > 0, "the problem must be satisfiable");
        Ok(())
    })
}

/// Test a trap space together with an `all_fixed_points` property (CEGAR checks the network
/// decoded with the points the trap space forces). The trap space forces `f_a(1) = 1`, and the
/// property forbids fixed points with `a = 1`, so `f_b` must have no fixed point: `f_b = !b`.
/// With `b = 1` in the trap space as well, `11` is a fixed point and the problem is unsatisfiable.
#[test]
fn trap_space_with_all_fixed_points() -> Result<(), anyhow::Error> {
    let mk_model = |trap: &str| {
        format!(
            "a -?? a\nb -?? b\n#! trap : ts : {trap}\n\
            #! all_fixed_points : no_a : when : equal : `a` : `1` :\n\
            #! all_fixed_points : no_a : then : equal : `a` : `0` :\n"
        )
    };
    for_each_monotonicity_encoding(|encoding| {
        let problem = problem_from_aeon(&mk_model(r#"{"a": 1}"#))?;
        let b = problem.find_variable("b").expect("`b` exists");
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        let model = solver.check()?.expect("The problem must be satisfiable.");
        check_trap_spaces(&encoder, &solver, &model)?;
        let functions = encoder.decode_update_functions(&[b], &solver, &model)?;
        anyhow::ensure!(functions[&b].evaluate(&[0]) == 1 && functions[&b].evaluate(&[1]) == 0);

        let problem = problem_from_aeon(&mk_model(r#"{"a": 1, "b": 1}"#))?;
        let (_, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        anyhow::ensure!(
            solver.check()?.is_none(),
            "the problem must be unsatisfiable"
        );
        Ok(())
    })
}

/// Test a trap space of a perturbed network with a fully specified function: `f_a = !a`, and the
/// perturbation fixes the regulation `a -| a`. `a = 0` is a trap space only if `f_a` reads `1`.
#[test]
fn trap_space_of_perturbed_fully_specified_function() -> Result<(), anyhow::Error> {
    let mk_model = |value: u32| {
        format!(
            "a -| a\n$a: !a\n\
            #! perturbation : declare : fix\n\
            #! perturbation : fix : must : regulation : a : a : {value}\n\
            #! perturbed : fix : trap : ts : {{\"a\": 0}}\n"
        )
    };
    for_each_monotonicity_encoding(|encoding| {
        let problem = problem_from_aeon(&mk_model(1))?;
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        let model = solver.check()?.expect("The problem must be satisfiable.");
        check_trap_spaces(&encoder, &solver, &model)?;

        let problem = problem_from_aeon(&mk_model(0))?;
        let (_, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        anyhow::ensure!(
            solver.check()?.is_none(),
            "the problem must be unsatisfiable"
        );
        Ok(())
    })
}

/// Test that the trap spaces of `perturbed-trap-candidate.aeon` force their candidate regulation perturbations:
/// `on` must be selected, `off` must not be (decoded as unperturbed, and unsatisfiable once its
/// selector is asserted).
#[test]
fn trap_spaces_force_candidate_regulation_perturbations() -> Result<(), anyhow::Error> {
    let model = std::fs::read_to_string("data/example_trap_space/perturbed-trap-candidate.aeon")?;
    for_each_monotonicity_encoding(|encoding| {
        let problem = problem_from_aeon(&model)?;
        let a = problem.find_variable("a").expect("`a` exists");
        let b = problem.find_variable("b").expect("`b` exists");

        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        let model = solver.check()?.expect("The problem must be satisfiable.");
        check_trap_spaces(&encoder, &solver, &model)?;

        let edge = PerturbedElement::Regulation {
            regulator: b,
            target: a,
        };
        anyhow::ensure!(encoder.decode_perturbed_element("on", edge, &model) == Some(1));
        anyhow::ensure!(
            encoder
                .decode_perturbed_element("off", edge, &model)
                .is_none()
        );

        // The decoded `None` above may only be Z3's default (`false`) for the selector, so also
        // check that selecting `off` is impossible: with `b -> a` fixed to 0, `f_a` reads 0 and
        // leaves `a = 1` in `ts_off`.
        let selector = encoder
            .perturbation_selector_symbol("off", edge)
            .expect("`off` is a candidate perturbation")
            .clone();
        solver.assert(&selector)?;
        anyhow::ensure!(
            solver.check()?.is_none(),
            "the candidate perturbation `off` must not be selectable"
        );
        Ok(())
    })
}

/// Test that each bound variable gets one of its allowed values: a single literal (`a`, `b`)
/// or one of two allowed values (`c`).
#[test]
fn space_variables_binding_restricts_the_allowed_values() -> Result<(), anyhow::Error> {
    let mut problem = mk_problem_with_space("a -?? a\nb -?? b\nc -?? c\n")?;
    let [a, b, c] = ["a", "b", "c"].map(|name| problem.find_variable(name).expect("exists"));
    let allowed_values = BTreeMap::from([
        (a, BTreeSet::from([One])),
        (b, BTreeSet::from([Any])),
        (c, BTreeSet::from([Zero, One])),
    ]);
    problem.assert_constraint(SpaceVariablesBinding::new("ts", allowed_values))?;

    let (encoder, mut solver) =
        prepare_solver_for_exact(problem, true, MonotonicityEncoding::InstantiatedEager)?;
    let model = solver.check()?.expect("The problem must be satisfiable.");
    let literals = encoder.decode_space("ts", &model);
    assert_eq!(literals[&a], Some(One));
    assert_eq!(literals[&b], Some(Any));
    assert!(matches!(literals[&c], Some(Zero | One)));
    Ok(())
}

/// Test that value propagation turns the atoms a binding fixes into constants: `a` in `{1}`
/// fixes both bounds, `b` in `{0, *}` fixes `low`, and `c` in `{0, 1}` makes both bounds one atom.
/// Without propagation, all bounds stay symbolic.
#[test]
fn bindings_propagate_bound_values() -> Result<(), anyhow::Error> {
    for propagate in [true, false] {
        let mut problem = mk_problem_with_space("a -?? a\nb -?? b\nc -?? c\n")?;
        let [a, b, c] = ["a", "b", "c"].map(|name| problem.find_variable(name).expect("exists"));
        let allowed_values = BTreeMap::from([
            (a, BTreeSet::from([One])),
            (b, BTreeSet::from([Zero, Any])),
            (c, BTreeSet::from([Zero, One])),
        ]);
        problem.assert_constraint(SpaceVariablesBinding::new("ts", allowed_values))?;

        let encoding = MonotonicityEncoding::InstantiatedEager;
        let encoder = ProblemEncoder::prepare(problem, propagate, encoding, true)?;

        let bounds = |var| {
            let low = encoder.state_atom("ts__low", var).clone();
            let high = encoder.state_atom("ts__high", var).clone();
            (low, high)
        };
        let values = |var| {
            let (low, high) = bounds(var);
            (low.as_value(), high.as_value())
        };

        if propagate {
            assert_eq!(values(a), (Some(1), Some(1)));
            assert_eq!(values(b), (Some(0), None));
            assert_eq!(values(c), (None, None));
            let (low, high) = bounds(c);
            assert_eq!(low, high);
        } else {
            for var in [a, b, c] {
                assert_eq!(values(var), (None, None));
            }
        }
    }
    Ok(())
}

/// Test that `*/*` does not enumerate the bound states of a space, and naming one is an error.
#[test]
fn state_projections_skip_space_bounds() -> Result<(), anyhow::Error> {
    let encoding = MonotonicityEncoding::InstantiatedEager;
    // The bounds of `ts` can take many values, but there is only one solution.
    let problem = mk_problem_with_space("a -?? a\n")?;
    let projection = [BlockingAtom::AllStates];
    let (_, mut solver) = prepare_solver_for_enumeration(problem, true, encoding, &projection)?;
    assert_eq!(solver.check_enumerate(|_, _, _| Ok(()))?, 1);

    let problem = mk_problem_with_space("a -?? a\n")?;
    let projection = [BlockingAtom::State("ts__low".to_string())];
    assert!(prepare_solver_for_enumeration(problem, true, encoding, &projection).is_err());
    Ok(())
}

/// Test that the space projections separate solutions that differ only in a space: the trap
/// space `ts` of `a` can be `a = 0`, `a = 1`, or `a = *`, which are three solutions with each
/// `#` atom, but one with `*/*`. Projecting an unknown space or variable is an error.
#[test]
fn space_projections_block_the_literals() -> Result<(), anyhow::Error> {
    let encoding = MonotonicityEncoding::InstantiatedEager;

    let count = |projection: &str| -> Result<usize, anyhow::Error> {
        let mut problem = mk_problem_with_space("a -?? a\n")?;
        problem.assert_constraint(SpaceIsTrapSpace::new("ts"))?;
        let projection = [BlockingAtom::from_str(projection)?];
        let (_, mut solver) = prepare_solver_for_enumeration(problem, true, encoding, &projection)?;
        solver.check_enumerate(|_, _, _| Ok(()))
    };

    for projection in ["#*/*", "#ts/*", "#*/a", "#ts/a"] {
        assert_eq!(count(projection)?, 3, "projection `{projection}`");
    }
    assert_eq!(count("*/*")?, 1);
    assert!(count("#nope/*").is_err());
    assert!(count("#ts/b").is_err());
    Ok(())
}

/// Test for rejected inputs: a trap space under a candidate output perturbation, and a space in a
/// multivalued model.
#[test]
fn invalid_inputs_are_rejected() -> Result<(), anyhow::Error> {
    // A trap space of a network with a candidate output perturbation.
    let mut problem = mk_problem_with_space("a -?? a\n")?;
    let a = problem.find_variable("a").expect("`a` exists");
    let entry = PerturbationEntry {
        value: PerturbationValue::Fixed(0),
        mode: PerturbationMode::May,
    };
    let candidate = BTreeMap::from([(PerturbedElement::Variable(a), entry)]);
    problem.declare_perturbation("cand", candidate)?;
    let perturbed = problem.assert_perturbed_constraint("cand", SpaceIsTrapSpace::new("ts"));
    assert!(perturbed.is_err());

    // A space in a multivalued model.
    let mut problem = InferenceProblem::new();
    problem.declare_variable("x", (0, 2));
    problem.declare_space("ts")?;
    let encoding = MonotonicityEncoding::InstantiatedEager;
    assert!(ProblemEncoder::prepare(problem, true, encoding, true).is_err());
    Ok(())
}
