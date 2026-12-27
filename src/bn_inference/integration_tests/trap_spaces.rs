//! Spaces and trap spaces. The main check is exhaustive, on the decoded network (perturbed, for a
//! trap space of a perturbed network): for every trap space and variable, every input in the space
//! (projected to the regulators) gives an output in the space; it also checks space comparisons
//! and update functions on spaces. The other tests cover variable bindings, the native syntax
//! (`#! space : ...`, space comparisons), projections, and rejected inputs. The legacy JSON
//! annotations (`#! trap`, `#! fix`) are tested in `legacy_annotations.rs`.

use crate::bn_inference::constraints::{
    SpaceIsTrapSpace, SpaceRelation, SpaceRelationKind, UpdateFunctionOnSpace,
    VariableInSpaceBinding,
};
use crate::bn_inference::integration_tests::{
    for_each_monotonicity_encoding, prepare_solver_for_enumeration, prepare_solver_for_exact,
    problem_from_aeon, problem_from_aeon_with,
};
use crate::bn_inference::{
    BlockingAtom, Encoder, InferenceProblem, PerturbedElement, ProblemEncoder, SpaceValue,
};
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use SpaceValue::{Any, One, Zero};
use biodivine_lib_param_bn::{RegulatoryGraph, VariableId};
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

/// The Boolean values that a value in a space (`0`, `1`, `*`) allows.
fn values(space_value: SpaceValue) -> Vec<u32> {
    match space_value {
        SpaceValue::Zero => vec![0],
        SpaceValue::One => vec![1],
        SpaceValue::Any => vec![0, 1],
    }
}

/// The mathematical truth of a space relation for two concrete spaces.
fn space_relation_holds(
    kind: SpaceRelationKind,
    left: &BTreeMap<VariableId, SpaceValue>,
    right: &BTreeMap<VariableId, SpaceValue>,
) -> bool {
    let bounds = |value: SpaceValue| match value {
        SpaceValue::Zero => (false, false),
        SpaceValue::One => (true, true),
        SpaceValue::Any => (false, true),
    };
    match kind {
        SpaceRelationKind::Subspace => left.iter().all(|(var, a)| {
            let (la, ha) = bounds(*a);
            let (lb, hb) = bounds(right[var]);
            (!lb || la) && (!ha || hb)
        }),
        SpaceRelationKind::Disjoint => left.iter().any(|(var, a)| {
            let (la, ha) = bounds(*a);
            let (lb, hb) = bounds(right[var]);
            (la && !hb) || (lb && !ha)
        }),
        SpaceRelationKind::Intersects => left.iter().all(|(var, a)| {
            let (la, ha) = bounds(*a);
            let (lb, hb) = bounds(right[var]);
            (!la || hb) && (!lb || ha)
        }),
        SpaceRelationKind::Equal => left == right,
        SpaceRelationKind::ProperSubspace => {
            space_relation_holds(SpaceRelationKind::Subspace, left, right) && left != right
        }
    }
}

/// Check `model` and the network decoded from it (as the CLI reports it) against the spaces:
///
/// - every space is non-empty;
/// - every (hard) space comparison holds (`VariableInSpaceBinding`);
/// - every space required to be a trap space is one, of the perturbed network for a trap space
///   asserted under a perturbation (each such requirement is checked separately);
/// - every update function on a space has its output (`UpdateFunctionOnSpace`).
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

    let mut spaces = BTreeMap::new();
    for space in problem.spaces() {
        let decoded = encoder.decode_space(&space, model);
        let space_values = decoded
            .iter()
            .map(|(var, value)| Some((*var, (*value)?)))
            .collect::<Option<BTreeMap<_, _>>>();
        let Some(space_values) = space_values else {
            anyhow::bail!("space `{space}` is empty: {decoded:?}");
        };
        spaces.insert(space, space_values);
    }
    let allowed = |space: &str, var| values(spaces[space][&var]);

    // The inputs in `space` (projected to the regulators of `var`), each with the output of `f_var`
    // under `perturbation`.
    let outputs = |space: &str, perturbation: &Option<String>, var| {
        let decoded = perturbation
            .as_ref()
            .map(|name| encoder.decode_perturbation(name, model))
            .unwrap_or_default();
        let perturbed = |element| decoded.get(&element).copied().flatten();
        let mut inputs = vec![Vec::new()];
        for regulator in problem[var].regulators_iter() {
            let element = PerturbedElement::Regulation {
                regulator,
                target: var,
            };
            let values = match perturbed(element) {
                Some(value) => vec![value],
                None => allowed(space, regulator),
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
        inputs
            .into_iter()
            .map(|input| {
                let output = perturbed(PerturbedElement::Variable(var))
                    .unwrap_or_else(|| functions[&var].evaluate(&input));
                (input, output)
            })
            .collect::<Vec<_>>()
    };

    for (constraint, perturbation) in problem.constraints() {
        if let Some(binding) = constraint.downcast_ref::<VariableInSpaceBinding>() {
            let (space, var) = (binding.space(), binding.variable());
            let value = spaces[space][&var];
            anyhow::ensure!(
                binding.values().contains(&value),
                "`#{space}/{}` is {value}, not one of {:?}",
                problem[var].name,
                binding.values()
            );
        } else if let Some(relation) = constraint.downcast_ref::<SpaceRelation>() {
            anyhow::ensure!(
                space_relation_holds(
                    relation.kind(),
                    &spaces[relation.left()],
                    &spaces[relation.right()]
                ),
                "space relation `{}` does not hold",
                relation.annotation()
            );
        } else if let Some(trap_space) = constraint.downcast_ref::<SpaceIsTrapSpace>() {
            let space = trap_space.space();
            for var in problem.variables() {
                for (input, output) in outputs(space, perturbation, var) {
                    anyhow::ensure!(
                        allowed(space, var).contains(&output),
                        "space `{space}` is not a trap space (perturbation {perturbation:?}): `{}` goes to {output} at {input:?}",
                        problem[var].name
                    );
                }
            }
        } else if let Some(on_space) = constraint.downcast_ref::<UpdateFunctionOnSpace>() {
            let (space, var) = (on_space.space(), on_space.variable());
            for (input, output) in outputs(space, perturbation, var) {
                anyhow::ensure!(
                    output == u32::from(on_space.output()),
                    "`${}/#{space}` is {output} at {input:?} (perturbation {perturbation:?})",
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
        "legacy-json-trap",
        "update-function-on-space",
        "update-function-on-space-larger",
        "position-constraints",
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
    let mk_model = |bindings: &str| {
        format!(
            "a -?? a\nb -?? b\n#! space : declare : ts\n{bindings}#! space : trap_space : ts :\n\
            #! all_fixed_points : no_a : when : equal : `a` : `1` :\n\
            #! all_fixed_points : no_a : then : equal : `a` : `0` :\n"
        )
    };
    let a_is_1 = "#! comparison : equal : `#ts/a` : 1 :\n";
    let b_is_1 = "#! comparison : equal : `#ts/b` : 1 :\n";
    for_each_monotonicity_encoding(|encoding| {
        let problem = problem_from_aeon(&mk_model(a_is_1))?;
        let b = problem.find_variable("b").expect("`b` exists");
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        let model = solver.check()?.expect("The problem must be satisfiable.");
        check_trap_spaces(&encoder, &solver, &model)?;
        let functions = encoder.decode_update_functions(&[b], &solver, &model)?;
        anyhow::ensure!(functions[&b].evaluate(&[0]) == 1 && functions[&b].evaluate(&[1]) == 0);

        let problem = problem_from_aeon(&mk_model(&format!("{a_is_1}{b_is_1}")))?;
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
            #! space : declare : ts\n\
            #! comparison : equal : `#ts/a` : 0 :\n\
            #! perturbed : fix : space : trap_space : ts :\n"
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

/// Test that the trap spaces of `perturbed-trap-candidate.aeon` force their candidate
/// perturbations: `on` and `ko` must be selected, `off` and `oe` must not be (decoded as
/// unperturbed, and unsatisfiable once their selector is asserted).
#[test]
fn trap_spaces_force_candidate_perturbations() -> Result<(), anyhow::Error> {
    let aeon = std::fs::read_to_string("data/example_trap_space/perturbed-trap-candidate.aeon")?;
    for_each_monotonicity_encoding(|encoding| {
        let problem = problem_from_aeon(&aeon)?;
        let a = problem.find_variable("a").expect("`a` exists");
        let b = problem.find_variable("b").expect("`b` exists");
        let edge = PerturbedElement::Regulation {
            regulator: b,
            target: a,
        };
        let output = PerturbedElement::Variable(a);

        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        let model = solver.check()?.expect("The problem must be satisfiable.");
        check_trap_spaces(&encoder, &solver, &model)?;
        anyhow::ensure!(encoder.decode_perturbed_element("on", edge, &model) == Some(1));
        anyhow::ensure!(encoder.decode_perturbed_element("ko", output, &model) == Some(0));
        anyhow::ensure!(
            encoder
                .decode_perturbed_element("off", edge, &model)
                .is_none()
        );
        anyhow::ensure!(
            encoder
                .decode_perturbed_element("oe", output, &model)
                .is_none()
        );

        // The decoded `None`s above may only be Z3's default (`false`) for the selectors, so also
        // check that selecting `off` or `oe` is impossible:
        // - `off`: with `b -> a` fixed to 0, `f_a` reads 0 and leaves `a = 1` in `ts_off`;
        // - `oe`: with `a` over-expressed, the update of `a` is 1 and leaves `a = 0` in `ts_oe`.
        for (name, element) in [("off", edge), ("oe", output)] {
            let problem = problem_from_aeon(&aeon)?;
            let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
            let selector = encoder
                .perturbation_selector_symbol(name, element)
                .expect("a candidate perturbation")
                .clone();
            solver.assert(&selector)?;
            anyhow::ensure!(
                solver.check()?.is_none(),
                "the candidate perturbation `{name}` must not be selectable"
            );
        }
        Ok(())
    })
}

/// Test that value propagation turns the atoms a binding fixes into constants: `a` in `{1}`
/// fixes both bounds, `b` in `{0, *}` fixes `low`, and `c` in `{0, 1}` makes both bounds one atom.
/// Without propagation, all bounds stay symbolic.
#[test]
fn bindings_propagate_bound_values() -> Result<(), anyhow::Error> {
    for propagate in [true, false] {
        let mut problem = mk_problem_with_space("a -?? a\nb -?? b\nc -?? c\n")?;
        let [a, b, c] = ["a", "b", "c"].map(|name| problem.find_variable(name).expect("exists"));
        for (variable, values) in [(a, vec![One]), (b, vec![Zero, Any]), (c, vec![Zero, One])] {
            let values = BTreeSet::from_iter(values);
            problem.assert_constraint(VariableInSpaceBinding::new("ts", variable, values))?;
        }

        let encoding = MonotonicityEncoding::InstantiatedEager;
        let encoder = ProblemEncoder::prepare(
            problem,
            propagate,
            encoding,
            true,
            crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY,
        )?;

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
fn space_projections_block_the_values() -> Result<(), anyhow::Error> {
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

/// Test that a space is never empty, even if it is not a trap space: the space `s` of the only
/// variable `a` is `0`, `1`, or `*` (three solutions), never empty.
#[test]
fn spaces_are_never_empty() -> Result<(), anyhow::Error> {
    let problem = problem_from_aeon("a -?? a\n#! space : declare : s\n")?;
    let encoding = MonotonicityEncoding::InstantiatedEager;
    let projection = [BlockingAtom::from_str("#s/*")?];
    let (encoder, mut solver) =
        prepare_solver_for_enumeration(problem, true, encoding, &projection)?;
    let count = solver.check_enumerate(|_, model, _| {
        assert!(
            encoder
                .decode_space("s", model)
                .values()
                .all(Option::is_some)
        );
        Ok(())
    })?;
    assert_eq!(count, 3);
    Ok(())
}

/// Test the space comparisons: `in` (two lines for one variable must both hold), `equal`, and
/// `not_equal`, which can be soft (read with weights) and can appear under a perturbation (where
/// the perturbation plays no role). Together, they cover every closed form of a binding: `a` in
/// `{0, *}` and in `{1, *}`, `b` in `{0}`, `c` in `{0, 1}` (`not_equal *`) and `{1}`, `d` in `{*}`.
#[test]
fn space_comparisons_bind_variables() -> Result<(), anyhow::Error> {
    let model = "a -?? a\nb -?? b\nc -?? c\nd -?? d\n\
        #! perturbation : declare : p\n\
        #! space : declare : ts\n\
        #! comparison : in : `#ts/a` : `{0, *}` :\n\
        #! comparison : in : `#ts/a` : `{1, *}` :\n\
        #! comparison : equal : `#ts/b` : 0 :\n\
        #! comparison : not_equal : `#ts/c` : `*` : weight : 1\n\
        #! perturbed : p : comparison : equal : `#ts/c` : 1 :\n\
        #! comparison : equal : `#ts/d` : `*` :\n";

    let hard_bindings = |problem: &InferenceProblem| {
        let bindings = problem
            .constraints()
            .filter(|(c, _)| c.downcast_ref::<VariableInSpaceBinding>().is_some());
        bindings.count()
    };
    // Read with weights, the `not_equal` binding is soft.
    assert_eq!(hard_bindings(&problem_from_aeon_with(model, true)?), 5);

    let problem = problem_from_aeon(model)?;
    assert_eq!(hard_bindings(&problem), 6);
    let [a, b, c, d] =
        ["a", "b", "c", "d"].map(|name| problem.find_variable(name).expect("exists"));
    let (encoder, mut solver) =
        prepare_solver_for_exact(problem, true, MonotonicityEncoding::InstantiatedEager)?;
    let model = solver.check()?.expect("The problem must be satisfiable.");
    let space_values = encoder.decode_space("ts", &model);
    assert_eq!(space_values[&a], Some(Any));
    assert_eq!(space_values[&b], Some(Zero));
    assert_eq!(space_values[&c], Some(One));
    assert_eq!(space_values[&d], Some(Any));
    Ok(())
}

/// Test that `$v/#c` forces `f_v` on the whole cube `c` (`equal`), and its complement
/// (`not_equal`): `f_v(1, *) = 0` and `f_v(0, 0) = 1`, checked on the decoded function.
#[test]
fn update_function_on_space_forces_outputs() -> Result<(), anyhow::Error> {
    let model = "a -?? v\nb -?? v\n\
        #! space : declare : c\n\
        #! comparison : equal : `#c/a` : 1 :\n\
        #! comparison : equal : `#c/b` : `*` :\n\
        #! comparison : equal : `$v/#c` : 0 :\n\
        #! space : declare : d\n\
        #! comparison : equal : `#d/a` : 0 :\n\
        #! comparison : equal : `#d/b` : 0 :\n\
        #! comparison : not_equal : `$v/#d` : 0 :\n";
    for_each_monotonicity_encoding(|encoding| {
        let problem = problem_from_aeon(model)?;
        let v = problem.find_variable("v").expect("`v` exists");
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        let model = solver.check()?.expect("The problem must be satisfiable.");
        let f_v = &encoder.decode_update_functions(&[v], &solver, &model)?[&v];
        for (input, output) in [([1, 0], 0), ([1, 1], 0), ([0, 0], 1)] {
            anyhow::ensure!(
                f_v.evaluate(&input) == output,
                "f_v{input:?} must be {output}"
            );
        }
        Ok(())
    })
}

/// Test `$v/#c` with a fully specified `f_v = a & b` (a formula, not a specification):
/// `f_v(1, 1) = 1` holds, `f_v(1, *) = 1` does not.
#[test]
fn update_function_on_space_of_fully_specified_function() -> Result<(), anyhow::Error> {
    let mk_model = |b: &str| {
        format!(
            "a -> v\nb -> v\n$v: a & b\n\
            #! space : declare : c\n\
            #! comparison : equal : `#c/a` : 1 :\n\
            #! comparison : equal : `#c/b` : `{b}` :\n\
            #! comparison : equal : `$v/#c` : 1 :\n"
        )
    };
    for_each_monotonicity_encoding(|encoding| {
        let (_, mut solver) =
            prepare_solver_for_exact(problem_from_aeon(&mk_model("1"))?, true, encoding)?;
        anyhow::ensure!(solver.check()?.is_some(), "`f_v(1, 1) = 1` must hold");
        let (_, mut solver) =
            prepare_solver_for_exact(problem_from_aeon(&mk_model("*"))?, true, encoding)?;
        anyhow::ensure!(solver.check()?.is_none(), "`f_v(1, *) = 1` must not hold");
        Ok(())
    })
}

/// Test `$v/#c` under a perturbation that fixes the regulation `b -> v` to 1: on the cube
/// `a = 1, b = 0`, the perturbed `f_v` reads `f_v(1, 1)`, which the perturbed line sets to 1,
/// while the wild-type line sets `f_v(1, 0)` to 0.
#[test]
fn update_function_on_space_under_perturbation() -> Result<(), anyhow::Error> {
    let model = "a -?? v\nb -?? v\n\
        #! perturbation : declare : p\n\
        #! perturbation : p : must : regulation : b : v : 1\n\
        #! space : declare : c\n\
        #! comparison : equal : `#c/a` : 1 :\n\
        #! comparison : equal : `#c/b` : 0 :\n\
        #! comparison : equal : `$v/#c` : 0 :\n\
        #! perturbed : p : comparison : equal : `$v/#c` : 1 :\n";
    for_each_monotonicity_encoding(|encoding| {
        let problem = problem_from_aeon(model)?;
        let v = problem.find_variable("v").expect("`v` exists");
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        let model = solver.check()?.expect("The problem must be satisfiable.");
        let f_v = &encoder.decode_update_functions(&[v], &solver, &model)?[&v];
        anyhow::ensure!(f_v.evaluate(&[1, 0]) == 0 && f_v.evaluate(&[1, 1]) == 1);
        Ok(())
    })
}

/// Test that malformed native space annotations are rejected, one case per rule.
#[test]
fn malformed_native_annotations_are_rejected() {
    for (annotations, error) in [
        // An incomplete line, an operand without backticks, an unknown operand, and an unknown
        // variable.
        (
            "#! space : declare : ts\n#! comparison : in : `#ts/a`",
            "is incomplete",
        ),
        (
            "#! space : declare : ts\n#! comparison : in : #ts/a : `{0, *}` :",
            "operand `#ts/a` must be enclosed in backticks",
        ),
        ("#! comparison : equal : `x` : 0 :", "`x` is not an operand"),
        (
            "#! space : declare : ts\n#! comparison : in : `#ts/x` : 0 :",
            "unknown variable `x`",
        ),
        // An invalid space value, and an unsupported combination (a variable in a space on the
        // right).
        (
            "#! space : declare : ts\n#! comparison : in : `#ts/a` : `{0, 2}` :",
            "`2` is not a space value",
        ),
        (
            "#! space : declare : ts\n#! comparison : equal : 0 : `#ts/a` :",
            "must be the left operand",
        ),
        // A declaration with a trailing `:`, the old binding syntax, a `weight` on a trap space
        // (always hard), and a misspelled key under `perturbed`.
        ("#! space : declare : ts :", "must end with the name"),
        (
            "#! space : declare : ts\n#! space : ts : a : 0",
            "Unexpected `ts` in `space`",
        ),
        (
            "#! space : declare : ts\n#! space : trap_space : ts : weight : 1",
            "Unexpected `weight`",
        ),
        (
            "#! space : declare : ts\n#! perturbation : declare : p\n#! perturbed : p : space : trap_spcae : ts :",
            "`perturbed : p`: Unexpected `trap_spcae` in `space`",
        ),
        // A bound state of a space named directly.
        (
            "#! space : declare : ts\n#! comparison : equal : `ts__low/a` : 1 :",
            "internal bound of a space",
        ),
        // An update function on a space with a symbolic output, a non-Boolean output, and a
        // `weight` (always hard).
        (
            "#! space : declare : ts\n#! comparison : equal : `$a/#ts` : `#ts/a` :",
            "cannot compare",
        ),
        (
            "#! space : declare : ts\n#! comparison : equal : `$a/#ts` : 2 :",
            "is not a Boolean output",
        ),
        (
            "#! space : declare : ts\n#! comparison : equal : `$a/#ts` : 0 : weight : 1",
            "always hard",
        ),
    ] {
        let model = format!("a -?? a\n{annotations}\n");
        let message = problem_from_aeon(&model)
            .err()
            .unwrap_or_else(|| panic!("`{annotations}` must be rejected"))
            .to_string();
        assert!(message.contains(error), "`{annotations}`: {message}");
    }
}

/// Test for rejected inputs: a space in a multivalued model.
#[test]
fn invalid_inputs_are_rejected() -> Result<(), anyhow::Error> {
    let mut problem = InferenceProblem::new();
    problem.declare_variable("x", (0, 2));
    problem.declare_space("ts")?;
    let encoding = MonotonicityEncoding::InstantiatedEager;
    assert!(
        ProblemEncoder::prepare(
            problem,
            true,
            encoding,
            true,
            crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY
        )
        .is_err()
    );
    Ok(())
}
