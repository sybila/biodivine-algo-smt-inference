use crate::bn_inference::InferenceProblem;
use crate::bn_inference::ProblemEncoder;
use crate::bn_inference::integration_tests::{
    assert_sidecars_block_solver, for_each_monotonicity_encoding, prepare_solver_for_exact,
    prepare_solver_for_optimize,
};
use biodivine_lib_param_bn::{BooleanNetwork, FnUpdate, ModelAnnotation, VariableId};
use std::collections::BTreeMap;

/// Create a simple fully specified network that has variables `a`, `b`, `c`
/// and a single fixed-point `010`.
fn make_one_fixed_point_network() -> (BooleanNetwork, VariableId, VariableId, VariableId) {
    let bn = BooleanNetwork::try_from(
        r#"
            a -?? c
            b -?? c
            $a: false
            $b: true
            $c: a & b
        "#,
    )
    .unwrap();
    (
        bn,
        VariableId::from_index(0),
        VariableId::from_index(1),
        VariableId::from_index(2),
    )
}

/// Same as [`make_one_fixed_point_network`] but the network has
/// two fixed-points, `010` and `111`
fn make_two_fixed_points_network() -> (BooleanNetwork, VariableId, VariableId, VariableId) {
    let bn = BooleanNetwork::try_from(
        r#"
        a -?? a
        a -?? c
        b -?? c
        $a: a
        $b: true
        $c: a & b
        "#,
    )
    .unwrap();
    (
        bn,
        VariableId::from_index(0),
        VariableId::from_index(1),
        VariableId::from_index(2),
    )
}

/// Test that we can find a single fixed-point.
#[test]
fn one_fixed_point_must_positive() -> Result<(), anyhow::Error> {
    let (bn, a, b, c) = make_one_fixed_point_network();
    for_each_monotonicity_encoding(|encoding| {
        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;

        let properties = ModelAnnotation::from_model_string(
            r#"
        #! state : declare : fix
        #! state : fixed_point : fix :
        #! comparison : equal : `fix/a`: 0 :
        #! comparison : equal : `fix/b`: 1 :
        #! comparison : equal : `fix/c`: 0 :
    "#,
        );
        problem.initialize_constraints(&bn, &properties)?;
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;

        let model = solver.check()?.expect("expected SAT");
        let fix = encoder.decode_state("fix", &model);
        assert_eq!(fix, BTreeMap::from_iter([(a, 0), (b, 1), (c, 0)]));
        Ok(())
    })
}

/// Test that we can detect that a fixed-point does not exist.
#[test]
fn one_fixed_point_must_negative() -> Result<(), anyhow::Error> {
    let (bn, _, _, _) = make_one_fixed_point_network();
    for_each_monotonicity_encoding(|encoding| {
        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;

        let properties = ModelAnnotation::from_model_string(
            r#"
        #! state : declare : fix
        #! state : fixed_point : fix :
        #! comparison : equal : `fix/a`: 1 :
        #! comparison : equal : `fix/b`: 1 :
        #! comparison : equal : `fix/c`: 0 :
    "#,
        );
        problem.initialize_constraints(&bn, &properties)?;
        let (_encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;

        assert!(solver.check()?.is_none());
        Ok(())
    })
}

/// Test that we can detect a fixed-point (010) within distance one of specification (110).
#[test]
fn one_fixed_point_may() -> Result<(), anyhow::Error> {
    let (bn, a, b, c) = make_one_fixed_point_network();
    for_each_monotonicity_encoding(|encoding| {
        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;

        let properties = ModelAnnotation::from_model_string(
            r#"
        #! state : declare : fix
        #! state : fixed_point : fix :
        #! comparison : equal : `fix/a`: 1 : weight : 0.5
        #! comparison : equal : `fix/b`: 1 : weight : 0.5
        #! comparison : equal : `fix/c`: 0 : weight : 0.5
    "#,
        );
        problem.initialize_constraints_and_weights(&bn, &properties)?;
        let (encoder, mut solver) = prepare_solver_for_optimize(problem, true, encoding)?;

        let model = solver.check()?.expect("expected SAT");
        let fix = encoder.decode_state("fix", &model);
        assert_eq!(fix, BTreeMap::from_iter([(a, 0), (b, 1), (c, 0)]));
        Ok(())
    })
}

/// Test that we can find two distinct fixed-points.
#[test]
fn two_fixed_point_must_positive() -> Result<(), anyhow::Error> {
    let (bn, a, b, c) = make_two_fixed_points_network();
    for_each_monotonicity_encoding(|encoding| {
        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;

        let properties = ModelAnnotation::from_model_string(
            r#"
        #! state : declare : fix1
        #! state : fixed_point : fix1 :
        #! comparison : equal : `fix1/a`: 0 :
        #! comparison : equal : `fix1/b`: 1 :
        #! comparison : equal : `fix1/c`: 0 :

        #! state : declare : fix2
        #! state : fixed_point : fix2 :
        #! comparison : equal : `fix2/a`: 1 :
        #! comparison : equal : `fix2/b`: 1 :
        #! comparison : equal : `fix2/c`: 1 :
    "#,
        );
        problem.initialize_constraints(&bn, &properties)?;
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;

        let model = solver.check()?.expect("expected SAT");
        assert_eq!(
            encoder.decode_state("fix1", &model),
            BTreeMap::from_iter([(a, 0), (b, 1), (c, 0)])
        );
        assert_eq!(
            encoder.decode_state("fix2", &model),
            BTreeMap::from_iter([(a, 1), (b, 1), (c, 1)])
        );
        Ok(())
    })
}

// Test that we can detect two fixed points (010 and 111) within distance one and two
// of a specification (000 and 101).
#[test]
fn two_fixed_point_may() -> Result<(), anyhow::Error> {
    let (bn, a, b, c) = make_two_fixed_points_network();
    for_each_monotonicity_encoding(|encoding| {
        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;

        let properties = ModelAnnotation::from_model_string(
            r#"
        #! state : declare : fix1
        #! state : fixed_point : fix1 :
        #! comparison : equal : `fix1/a`: 0 : weight : 0.5
        #! comparison : equal : `fix1/b`: 0 : weight : 0.5
        #! comparison : equal : `fix1/c`: 0 : weight : 0.5

        #! state : declare : fix2
        #! state : fixed_point : fix2 :
        #! comparison : equal : `fix2/a`: 1 : weight : 0.5
        #! comparison : equal : `fix2/b`: 0 : weight : 0.5
        #! comparison : equal : `fix2/c`: 1 : weight : 0.5
    "#,
        );
        problem.initialize_constraints_and_weights(&bn, &properties)?;
        let (encoder, mut solver) = prepare_solver_for_optimize(problem, true, encoding)?;

        let model = solver.check()?.expect("expected SAT");
        assert_eq!(
            encoder.decode_state("fix1", &model),
            BTreeMap::from_iter([(a, 0), (b, 1), (c, 0)])
        );
        assert_eq!(
            encoder.decode_state("fix2", &model),
            BTreeMap::from_iter([(a, 1), (b, 1), (c, 1)])
        );
        Ok(())
    })
}

/// Test that we can detect one fixed-point out of two (010 and 111) within distance
/// two of specification (001) where the final fixed-point is determined by
/// specification weights.
#[test]
fn one_in_two_fixed_point_optimize() -> Result<(), anyhow::Error> {
    let (bn, a, b, c) = make_two_fixed_points_network();
    for_each_monotonicity_encoding(|encoding| {
        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;

        // First, build the specification such that `010` is the optimal fixed-point.
        let properties = ModelAnnotation::from_model_string(
            r#"
        #! state : declare : fix
        #! state : fixed_point : fix :
        #! comparison : equal : `fix/a`: 0 : weight : 0.66
        #! comparison : equal : `fix/b`: 0 : weight : 0.25
        #! comparison : equal : `fix/c`: 1 : weight : 0.25
    "#,
        );
        problem.initialize_constraints_and_weights(&bn, &properties)?;
        let (encoder, mut solver) = prepare_solver_for_optimize(problem, true, encoding)?;

        let model = solver.check()?.expect("expected SAT");
        assert_eq!(
            encoder.decode_state("fix", &model),
            BTreeMap::from_iter([(a, 0), (b, 1), (c, 0)])
        );

        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;

        // Second, rebuild the specification to prefer `111`.
        // 0.25 + 0.25 < 0.66 + 0.25
        let properties = ModelAnnotation::from_model_string(
            r#"
        #! state : declare : fix
        #! state : fixed_point : fix :
        #! comparison : equal : `fix/a`: 0 : weight : 0.25
        #! comparison : equal : `fix/b`: 0 : weight : 0.25
        #! comparison : equal : `fix/c`: 1 : weight : 0.66
    "#,
        );
        problem.initialize_constraints_and_weights(&bn, &properties)?;
        let (encoder, mut solver) = prepare_solver_for_optimize(problem, true, encoding)?;

        let model = solver.check()?.expect("expected SAT");
        assert_eq!(
            encoder.decode_state("fix", &model),
            BTreeMap::from_iter([(a, 1), (b, 1), (c, 1)])
        );
        Ok(())
    })
}

#[test]
fn essentiality_positive() -> Result<(), anyhow::Error> {
    let (mut bn, a, _b, c) = make_one_fixed_point_network();
    // Make a -> c essential
    bn.as_graph_mut().remove_regulation(a, c).unwrap();
    bn.as_graph_mut().add_string_regulation("a -? c").unwrap();

    for_each_monotonicity_encoding(|encoding| {
        let problem = InferenceProblem::from_partially_specified_network(&bn)?;
        let (_encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        assert!(solver.check()?.is_some());
        Ok(())
    })
}

#[test]
fn essentiality_negative() -> Result<(), anyhow::Error> {
    let (mut bn, a, b, c) = make_one_fixed_point_network();
    // Make a -> c essential
    bn.as_graph_mut().remove_regulation(a, c).unwrap();
    bn.as_graph_mut().add_string_regulation("a -? c").unwrap();
    // But don't use it in the actual update function.
    bn.set_update_function(c, Some(FnUpdate::Var(b))).unwrap();

    for_each_monotonicity_encoding(|encoding| {
        let problem = InferenceProblem::from_partially_specified_network(&bn)?;
        let encoder = ProblemEncoder::prepare(
            problem,
            true,
            encoding,
            true,
            crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY,
        )?;
        assert_sidecars_block_solver(encoder)?;
        Ok(())
    })
}

#[test]
fn monotonicity_positive() -> Result<(), anyhow::Error> {
    let (mut bn, a, _b, c) = make_one_fixed_point_network();
    // Make a -> c an activation
    bn.as_graph_mut().remove_regulation(a, c).unwrap();
    bn.as_graph_mut().add_string_regulation("a ->? c").unwrap();

    for_each_monotonicity_encoding(|encoding| {
        let problem = InferenceProblem::from_partially_specified_network(&bn)?;
        let (_encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        assert!(solver.check()?.is_some());

        // Now make the update function negative in `a` and check that the solver is not sat.
        let mut bn_neg = bn.clone();
        bn_neg
            .set_update_function(c, Some(FnUpdate::Var(a).negation()))
            .unwrap();

        let problem = InferenceProblem::from_partially_specified_network(&bn_neg)?;
        let encoder = ProblemEncoder::prepare(
            problem,
            true,
            encoding,
            true,
            crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY,
        )?;
        assert_sidecars_block_solver(encoder)?;
        Ok(())
    })
}

#[test]
fn monotonicity_negative() -> Result<(), anyhow::Error> {
    let (mut bn, a, _, c) = make_one_fixed_point_network();
    // Make a -> c an inhibition
    bn.as_graph_mut().remove_regulation(a, c).unwrap();
    bn.as_graph_mut().add_string_regulation("a -|? c").unwrap();

    for_each_monotonicity_encoding(|encoding| {
        let problem = InferenceProblem::from_partially_specified_network(&bn)?;
        let encoder = ProblemEncoder::prepare(
            problem,
            true,
            encoding,
            true,
            crate::bn_inference::DEFAULT_MAX_SPEC_EXPANSION_ARITY,
        )?;
        assert_sidecars_block_solver(encoder)?;

        // Now make the update function negative in `a` and check that the solver is sat.
        let mut bn_neg = bn.clone();
        bn_neg
            .set_update_function(c, Some(FnUpdate::Var(a).negation()))
            .unwrap();

        let problem = InferenceProblem::from_partially_specified_network(&bn_neg)?;
        let (_encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        assert!(solver.check()?.is_some());
        Ok(())
    })
}
