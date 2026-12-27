use crate::bn_inference::InferenceProblem;
use crate::bn_inference::ProblemEncoder;
use crate::bn_inference::constraints::{StateIsFixedPoint, ValueComparison, space_bounds};
use crate::bn_inference::integration_tests::{
    assert_sidecars_block_solver, for_each_monotonicity_encoding, prepare_solver_for_exact,
    problem_from_aeon,
};
use crate::bn_inference::{DEFAULT_MAX_SPEC_EXPANSION_ARITY, Encoder};
use crate::smt_solver::FnSpec;
use crate::smt_solver::SoftConstraintStrategy;
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use biodivine_lib_param_bn::{BooleanNetwork, FnUpdate, RegulatoryGraph};
use z3::ast::Ast;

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
        let encoder = ProblemEncoder::prepare(
            problem,
            true,
            encoding,
            true,
            DEFAULT_MAX_SPEC_EXPANSION_ARITY,
        )
        .unwrap();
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
        let encoder = ProblemEncoder::prepare(
            problem,
            true,
            encoding,
            true,
            DEFAULT_MAX_SPEC_EXPANSION_ARITY,
        )
        .unwrap();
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
    let mut encoder = ProblemEncoder::prepare(
        problem,
        true,
        MonotonicityEncoding::InstantiatedEager,
        true,
        DEFAULT_MAX_SPEC_EXPANSION_ARITY,
    )
    .unwrap();
    let Err(err) = encoder.into_solver(SoftConstraintStrategy::HARD, None) else {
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

#[test]
fn fully_specified_trap_space_spec_is_not_quantified() -> Result<(), anyhow::Error> {
    // A fully specified update function in a trap-space constraint used to be encoded as a
    // quantified formula with the (possibly symbolic) space bounds as free variables. Z3 then
    // returned `UNKNOWN` with `(incomplete quantifiers)` on larger models (issue #23). The
    // specification is now expanded over the finitely many Boolean inputs instead.
    let aeon = r#"
        a -? b
        $b: a
        #! space : declare : ts
        #! comparison : equal : `#ts/a` : `*` :
        #! comparison : equal : `#ts/b` : `*` :
        #! space : trap_space : ts :
    "#;
    let spec_of = |encoder: &ProblemEncoder| {
        let a = encoder.problem().find_variable("a").unwrap();
        let b = encoder.problem().find_variable("b").unwrap();
        let spec = FnSpec::new(
            vec![space_bounds(encoder, "ts", a)],
            space_bounds(encoder, "ts", b),
        );
        (b, spec)
    };

    let problem = problem_from_aeon(aeon)?;
    let encoder = ProblemEncoder::prepare(
        problem,
        true,
        MonotonicityEncoding::InstantiatedEager,
        true,
        DEFAULT_MAX_SPEC_EXPANSION_ARITY,
    )?;
    let (b, spec) = spec_of(&encoder);
    let encoded = encoder.encode_update_function_spec(b, spec);
    let formula = encoded
        .formula
        .expect("a fully specified function is a formula");
    assert!(
        !formula.to_string().contains("forall"),
        "unexpected quantified specification: {formula}"
    );
    assert_ne!(formula.kind(), z3::AstKind::Quantifier);

    // The expansion cutoff is configurable; lowering it keeps the quantified form.
    let problem = problem_from_aeon(aeon)?;
    let encoder = ProblemEncoder::prepare(
        problem,
        true,
        MonotonicityEncoding::InstantiatedEager,
        true,
        0,
    )?;
    let (b, spec) = spec_of(&encoder);
    let encoded = encoder.encode_update_function_spec(b, spec);
    let formula = encoded
        .formula
        .expect("a fully specified function is a formula");
    assert!(
        formula.to_string().contains("forall"),
        "expected a quantified specification with cutoff 0: {formula}"
    );
    Ok(())
}

#[test]
fn monotone_fully_specified_spec_uses_extreme_points() -> Result<(), anyhow::Error> {
    // `a ->? b` declares that the fully specified `$b: a` is positive monotone in `a`.
    let aeon = r#"
        a ->? b
        $b: a
        #! space : declare : ts
        #! comparison : equal : `#ts/a` : `*` :
        #! comparison : equal : `#ts/b` : `*` :
        #! space : trap_space : ts :
    "#;
    let problem = problem_from_aeon(aeon)?;
    let encoder = ProblemEncoder::prepare(
        problem,
        true,
        MonotonicityEncoding::InstantiatedEager,
        true,
        DEFAULT_MAX_SPEC_EXPANSION_ARITY,
    )?;
    let a = encoder.problem().find_variable("a").unwrap();
    let b = encoder.problem().find_variable("b").unwrap();
    let spec = FnSpec::new(
        vec![space_bounds(&encoder, "ts", a)],
        space_bounds(&encoder, "ts", b),
    );
    let formula = encoder
        .encode_update_function_spec(b, spec.clone())
        .formula
        .expect("a fully specified function is a formula");
    let monotone_arguments = encoder
        .update_function_monotone_arguments(b)
        .expect("the declared monotonicity must be available");
    assert!(monotone_arguments.contains_key(&0));

    let output = |inputs: &[z3::ast::Bool]| {
        let inputs = inputs
            .iter()
            .cloned()
            .map(crate::smt_solver::TypedAst::Bool)
            .collect::<Vec<_>>();
        encoder
            .mk_update_function_call(b, &inputs)
            .as_bool()
            .expect("Boolean update function")
            .clone()
    };
    let expected = spec.mk_expanded_monotone_with(output, monotone_arguments);
    assert_eq!(
        formula.to_string(),
        expected.to_string(),
        "the monotone extreme-point expansion must be used"
    );

    // The extreme-point expansion is equivalent to the quantified specification.
    let quantified = spec.mk_quantified_with(output);
    let solver = z3::Solver::new();
    solver.assert(formula.iff(&quantified).not());
    assert_eq!(solver.check(), z3::SatResult::Unsat);
    Ok(())
}
