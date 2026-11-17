//! Spaces in the inference problem: declaration, variable bindings, the legacy JSON
//! annotations (`#! fix`, `#! trap`), and state projections. Nothing here makes a space a trap
//! space.

use crate::bn_inference::constraints::SpaceVariablesBinding;
use crate::bn_inference::integration_tests::{
    prepare_solver_for_enumeration, prepare_solver_for_exact, problem_from_aeon,
};
use crate::bn_inference::{BlockingAtom, InferenceProblem, ProblemEncoder, SpaceLiteral};
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use SpaceLiteral::{Any, One, Zero};
use biodivine_lib_param_bn::{ModelAnnotation, RegulatoryGraph, VariableId};
use std::collections::{BTreeMap, BTreeSet};

const ENCODING: MonotonicityEncoding = MonotonicityEncoding::InstantiatedEager;

/// A problem with the Boolean variables `a`, `b`, `c` and unknown update functions.
fn mk_test_problem() -> (InferenceProblem, [VariableId; 3]) {
    let graph = RegulatoryGraph::try_from("a -?? a\nb -?? b\nc -?? c\n").unwrap();
    let problem = InferenceProblem::from_regulatory_graph(&graph).unwrap();
    let variables = ["a", "b", "c"].map(|name| problem.find_variable(name).unwrap());
    (problem, variables)
}

/// The literals of the space `ts` in some solution of `problem`.
fn solve_space(
    problem: InferenceProblem,
) -> Result<BTreeMap<VariableId, Option<SpaceLiteral>>, anyhow::Error> {
    let (encoder, mut solver) = prepare_solver_for_exact(problem, true, ENCODING)?;
    let model = solver.check()?.expect("The problem must be satisfiable.");
    Ok(encoder.decode_space("ts", &model))
}

/// Each bound variable gets one of its allowed values in the solution: a single literal
/// (`a`, `b`) or one of two literals (`c`).
#[test]
fn space_variables_binding_restricts_the_allowed_values() -> Result<(), anyhow::Error> {
    let (mut problem, [a, b, c]) = mk_test_problem();
    problem.declare_space("ts")?;
    let allowed_values = BTreeMap::from([
        (a, BTreeSet::from([One])),
        (b, BTreeSet::from([Any])),
        (c, BTreeSet::from([Zero, One])),
    ]);
    problem.assert_constraint(SpaceVariablesBinding::new("ts", allowed_values))?;

    let literals = solve_space(problem)?;
    assert_eq!(literals[&a], Some(One));
    assert_eq!(literals[&b], Some(Any));
    assert!(matches!(literals[&c], Some(Zero | One)));
    Ok(())
}

/// A space cannot be declared twice or over a declared state, a binding needs at least one
/// variable, and `prepare` rejects a space in a multivalued model.
#[test]
fn invalid_spaces_are_rejected() -> Result<(), anyhow::Error> {
    let (mut problem, _) = mk_test_problem();
    problem.declare_space("ts")?;
    assert!(problem.declare_space("ts").is_err());
    problem.declare_state("other__high");
    assert!(problem.declare_space("other").is_err());
    let no_variables = SpaceVariablesBinding::new("ts", BTreeMap::new());
    assert!(problem.assert_constraint(no_variables).is_err());

    // A space in a model with a multivalued variable.
    let mut problem = InferenceProblem::new();
    problem.declare_variable("x", (0, 2));
    problem.declare_space("ts")?;
    assert!(ProblemEncoder::prepare(problem, true, ENCODING, true).is_err());
    Ok(())
}

/// `#! fix` declares a fixed-point state with the listed values; malformed input is an error.
#[test]
fn json_fixed_points_are_read() -> Result<(), anyhow::Error> {
    // The regulations force `a = b`, so the fixed point with `a = 1` is `11`.
    let model = |json: &str| format!("a -> b\nb -> a\n#!fix:s:#`{json}`#\n");
    let problem = problem_from_aeon(&model(r#"{"a": 1}"#))?;
    let (encoder, mut solver) = prepare_solver_for_exact(problem, true, ENCODING)?;
    let model_values = solver.check()?.expect("The problem must be satisfiable.");
    let state = encoder.decode_state("s", &model_values);
    assert_eq!(Vec::from_iter(state.into_values()), vec![1, 1]);

    // Invalid JSON, and an unknown variable.
    assert!(problem_from_aeon(&model(r#"{"a": }"#)).is_err());
    assert!(problem_from_aeon(&model(r#"{"x": 1}"#)).is_err());
    Ok(())
}

/// `#! trap` declares the space and binds its variables to the listed literals; malformed
/// input is an error.
#[test]
fn json_trap_spaces_are_read() -> Result<(), anyhow::Error> {
    let annotation =
        |json: &str| ModelAnnotation::from_model_string(&format!("#!trap:ts:#`{json}`#\n"));

    let (mut problem, [a, b, _]) = mk_test_problem();
    problem.initialize_json_trap_spaces(&annotation(r#"{"a": 0, "b": [1, "*"]}"#))?;
    let literals = solve_space(problem)?;
    assert_eq!(literals[&a], Some(Zero));
    assert!(matches!(literals[&b], Some(One | Any)));

    // A wrong literal, and an empty set of literals.
    for json in [r#"{"a": 2}"#, r#"{"a": []}"#] {
        let (mut problem, _) = mk_test_problem();
        let result = problem.initialize_json_trap_spaces(&annotation(json));
        assert!(result.is_err(), "`{json}` must be rejected");
    }
    // A missing space name.
    let (mut problem, _) = mk_test_problem();
    let no_name = ModelAnnotation::from_model_string("#!trap:#`{\"a\": 0}`#\n");
    assert!(problem.initialize_json_trap_spaces(&no_name).is_err());
    Ok(())
}

/// `*/*` does not enumerate the bound states of a space, and naming one is an error.
#[test]
fn state_projections_skip_space_bounds() -> Result<(), anyhow::Error> {
    // The bounds of `ts` can take many values, but `*/*` does not enumerate them.
    let (mut problem, _) = mk_test_problem();
    problem.declare_space("ts")?;
    let projection = [BlockingAtom::AllStates];
    let (_, mut solver) = prepare_solver_for_enumeration(problem, true, ENCODING, &projection)?;
    assert_eq!(solver.check_enumerate(|_, _, _| Ok(()))?, 1);

    // A bound state cannot be named in a projection.
    let (mut problem, _) = mk_test_problem();
    problem.declare_space("ts")?;
    let projection = [BlockingAtom::State("ts__low".to_string())];
    assert!(prepare_solver_for_enumeration(problem, true, ENCODING, &projection).is_err());
    Ok(())
}
