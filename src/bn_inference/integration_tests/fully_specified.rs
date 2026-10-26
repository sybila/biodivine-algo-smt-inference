use crate::bn_inference::InferenceProblem;
use crate::bn_inference::InferenceProblemEncoder;
use crate::bn_inference::constraints::{StateIsFixedPoint, ValueComparison};
use crate::bn_inference::integration_tests::{
    assert_sidecars_block_solver, for_each_monotonicity_encoding, prepare_solver_for_exact,
};
use crate::smt_solver::SoftConstraintStrategy;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use biodivine_lib_param_bn::{BooleanNetwork, FnUpdate, RegulatoryGraph};

#[test]
fn fully_specified_positive() {
    // Test that fully specified functions can be encoded/decoded and are honored by the solver.

    let psbn = BooleanNetwork::try_from(
        r#"
        a -> out
        b -| out
        $out: a & !b
    "#,
    )
    .unwrap();

    let out = psbn.as_graph().find_variable("out").unwrap();

    for_each_monotonicity_encoding(|encoding| {
        let problem = InferenceProblem::from_partially_specified_network(&psbn).unwrap();
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding).unwrap();

        let model = solver.check().unwrap().expect("expected SAT");
        let inferred = encoder
            .decode_boolean_network(&solver, &model, true)
            .unwrap();

        // For complex functions, the translation could produce a different syntax; but this function
        // is so simple the output should be deterministically the same.
        assert_eq!(
            inferred.get_update_function(out),
            psbn.get_update_function(out)
        );
        Ok(())
    })
    .unwrap();
}

#[test]
fn fully_specified_with_fix() {
    // Test that setting a fully specified function can enforce specific values for other functions.

    let psbn = BooleanNetwork::try_from(
        r#"
        a -> out
        b -| out
        $out: a & !b
    "#,
    )
    .unwrap();

    let a = psbn.as_graph().find_variable("a").unwrap();
    let b = psbn.as_graph().find_variable("b").unwrap();
    let out = psbn.as_graph().find_variable("out").unwrap();

    for_each_monotonicity_encoding(|encoding| {
        let mut problem = InferenceProblem::from_partially_specified_network(&psbn).unwrap();

        // Assert that there is a fixed-point with `out=1`; This should enforce `$a: true` and `$b: false`.
        assert!(problem.declare_state("test_state"));
        problem
            .assert_constraint(StateIsFixedPoint::new("test_state"))
            .unwrap();
        problem
            .assert_constraint(ValueComparison::variable_assignment("test_state", out, 1))
            .unwrap();

        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding).unwrap();

        let model = solver.check().unwrap().expect("expected SAT");
        let inferred = encoder
            .decode_boolean_network(&solver, &model, true)
            .unwrap();

        assert_eq!(
            inferred.get_update_function(out),
            psbn.get_update_function(out)
        );
        assert_eq!(inferred.get_update_function(a), &Some(FnUpdate::mk_true()),);
        assert_eq!(inferred.get_update_function(b), &Some(FnUpdate::mk_false()),);
        Ok(())
    })
    .unwrap();
}

#[test]
fn fully_specified_breaks_monotonicity() {
    // Fully specified functions that break monotonicity make `check_sidecars` return UNSAT.

    let psbn = BooleanNetwork::try_from(
        r#"
        a -> out
        b -| out
        $out: a & b
    "#,
    )
    .unwrap();

    for_each_monotonicity_encoding(|encoding| {
        let problem = InferenceProblem::from_partially_specified_network(&psbn).unwrap();
        let encoder = InferenceProblemEncoder::prepare(problem, true, encoding, true).unwrap();
        assert_sidecars_block_solver(encoder)?;
        Ok(())
    })
    .unwrap();
}

#[test]
fn fully_specified_breaks_essentiality() {
    // Fully specified functions that break essentiality make `check_sidecars` return UNSAT.

    let psbn = BooleanNetwork::try_from(
        r#"
        a -> out
        b -| out
        $out: a
    "#,
    )
    .unwrap();

    for_each_monotonicity_encoding(|encoding| {
        let problem = InferenceProblem::from_partially_specified_network(&psbn).unwrap();
        let encoder = InferenceProblemEncoder::prepare(problem, true, encoding, true).unwrap();
        assert_sidecars_block_solver(encoder)?;
        Ok(())
    })
    .unwrap();
}

#[test]
fn into_solver_requires_sidecar_check() {
    let psbn = BooleanNetwork::try_from(
        r#"
        a -> out
        b -| out
        $out: a & !b
    "#,
    )
    .unwrap();

    let problem = InferenceProblem::from_partially_specified_network(&psbn).unwrap();
    let mut encoder = InferenceProblemEncoder::prepare(
        problem,
        true,
        MonotonicityEncoding::InstantiatedEager,
        true,
    )
    .unwrap();
    let Err(err) = encoder.into_solver(SoftConstraintStrategy::HARD) else {
        panic!("into_solver must reject a skipped sidecar check");
    };
    assert!(err.to_string().contains("check_sidecars"), "{err}");
}

#[test]
fn int_domain_encoding_basic() {
    // A basic test to verify that int variables with uninterpreted functions can be encoded.

    let rg = RegulatoryGraph::try_from("a -> b").unwrap();

    for_each_monotonicity_encoding(|encoding| {
        let mut problem = InferenceProblem::new();
        problem.declare_variable("a", (0, 2));
        problem.declare_variable("b", (0, 1));
        problem.initialize_regulatory_graph(&rg).unwrap();

        assert!(problem.declare_state("s"));
        problem
            .assert_constraint(StateIsFixedPoint::new("s"))
            .unwrap();

        let (_encoder, mut solver) = prepare_solver_for_exact(problem, false, encoding).unwrap();

        assert!(solver.check().unwrap().is_some());
        Ok(())
    })
    .unwrap();
}
