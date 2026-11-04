use crate::bn_inference::InferenceProblem;
use crate::bn_inference::integration_tests::{
    for_each_monotonicity_encoding, prepare_solver_for_exact, prepare_solver_for_optimize,
};
use biodivine_lib_param_bn::{BooleanNetwork, ModelAnnotation, VariableId};
use std::collections::BTreeMap;

/// Create a simple partially specified network that has variables `a`, `b`, `c`
/// and a single fixed-point (`010` or `011`, depending on chosen function).
///
/// The essentiality and monotonicity constraints should leave only two possible
/// interpretations for the `f` function.
fn make_one_fixed_point_network() -> (BooleanNetwork, VariableId, VariableId, VariableId) {
    let bn = BooleanNetwork::try_from(
        r#"
            a -> c
            b -> c
            $a: false
            $b: true
            $c: f(a, b)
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

#[test]
fn one_fixed_point_both_possible() -> Result<(), anyhow::Error> {
    // Check that both fixed-points of the one-fixed-point network are actually possible.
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

        let fun = encoder.decode_update_function(c, &solver, &model)?;
        let (bdd_ctx, fun_bdd) = fun.as_bdd();
        let expected = bdd_ctx.eval_expression_string("x_0 & x_1");
        assert_eq!(expected, fun_bdd);

        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;

        let properties = ModelAnnotation::from_model_string(
            r#"
        #! state : declare : fix
        #! state : fixed_point : fix :
        #! comparison : equal : `fix/a`: 0 :
        #! comparison : equal : `fix/b`: 1 :
        #! comparison : equal : `fix/c`: 1 :
    "#,
        );
        problem.initialize_constraints(&bn, &properties)?;
        let (encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;

        let model = solver.check()?.expect("expected SAT");
        let fix = encoder.decode_state("fix", &model);
        assert_eq!(fix, BTreeMap::from_iter([(a, 0), (b, 1), (c, 1)]));

        let fun = encoder.decode_update_function(c, &solver, &model)?;
        let (bdd_ctx, fun_bdd) = fun.as_bdd();
        let expected = bdd_ctx.eval_expression_string("x_0 | x_1");
        assert_eq!(expected, fun_bdd);
        Ok(())
    })
}

#[test]
fn non_positive_weights_are_rejected() -> Result<(), anyhow::Error> {
    let (bn, _, _, _) = make_one_fixed_point_network();
    for weight in ["0", "-1"] {
        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;
        let properties = ModelAnnotation::from_model_string(&format!(
            "#! state : declare : fix\n#! comparison : equal : `fix/a`: 1 : weight : {weight}"
        ));
        let error = problem
            .initialize_constraints_and_weights(&bn, &properties)
            .expect_err("non-positive weight must be rejected");
        assert!(error.to_string().contains("must be positive"));
    }
    Ok(())
}

#[test]
fn one_fixed_point_optimize() -> Result<(), anyhow::Error> {
    // Select a specification (110) that has distance 1 to 010 and distance 2 to 011, meaning
    // this should prefer the AND interpretation.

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

        let fun = encoder.decode_update_function(c, &solver, &model)?;
        let (bdd_ctx, fun_bdd) = fun.as_bdd();
        let expected = bdd_ctx.eval_expression_string("x_0 & x_1");
        assert_eq!(expected, fun_bdd);

        // And now do the same thing the other way around. Specification 111 has distance one to 011,
        // but distance 2 to 010, so the OR interpretation should be preferred.

        let mut problem = InferenceProblem::from_partially_specified_network(&bn)?;

        let properties = ModelAnnotation::from_model_string(
            r#"
        #! state : declare : fix
        #! state : fixed_point : fix :
        #! comparison : equal : `fix/a`: 1 : weight : 0.5
        #! comparison : equal : `fix/b`: 1 : weight : 0.5
        #! comparison : equal : `fix/c`: 1 : weight : 0.5
    "#,
        );
        problem.initialize_constraints_and_weights(&bn, &properties)?;
        let (encoder, mut solver) = prepare_solver_for_optimize(problem, true, encoding)?;

        let model = solver.check()?.expect("expected SAT");
        let fix = encoder.decode_state("fix", &model);
        assert_eq!(fix, BTreeMap::from_iter([(a, 0), (b, 1), (c, 1)]));

        let fun = encoder.decode_update_function(c, &solver, &model)?;
        let (bdd_ctx, fun_bdd) = fun.as_bdd();
        let expected = bdd_ctx.eval_expression_string("x_0 | x_1");
        assert_eq!(expected, fun_bdd);
        Ok(())
    })
}
