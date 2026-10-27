use crate::bn_inference::constraints::StateIsFixedPoint;
use crate::bn_inference::integration_tests::prepare_solver_for_exact;
use crate::bn_inference::{
    BlockingAtom, InferenceProblem, InferenceProblemIterator, PerturbationValue, WildTypeEncoder,
};
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use biodivine_lib_param_bn::{BooleanNetwork, ModelAnnotation, RegulatoryGraph};
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

/// Complete two-variable network with unknown regulations.
const COMPLETE_NETWORK: &str = r#"
a -?? a
b -?? a
a -?? b
b -?? b
"#;

/// Build a Boolean problem from an annotated `.aeon` string.
fn problem_from_aeon(model: &str) -> Result<InferenceProblem, anyhow::Error> {
    let psbn = BooleanNetwork::try_from(model).map_err(anyhow::Error::msg)?;
    let annotation = ModelAnnotation::from_model_string(model);
    let mut problem = InferenceProblem::from_partially_specified_network(&psbn)?;
    problem.initialize_constraints(&psbn, &annotation)?;
    Ok(problem)
}

/// Enumerate every model unique in `projection`, decoding `perturbation` from each.
fn enumerate_values(
    problem: InferenceProblem,
    perturbation: &str,
    projection: &[BlockingAtom],
) -> Result<Vec<BTreeMap<String, u32>>, anyhow::Error> {
    let (encoder, solver) =
        prepare_solver_for_exact(problem, true, MonotonicityEncoding::InstantiatedEager)?;
    let iterator = InferenceProblemIterator::new(&encoder, solver, projection)?;
    let mut result = Vec::new();
    for model in iterator {
        let decoded = encoder
            .decode_perturbation(perturbation, &model?)
            .into_iter()
            .map(|(var, value)| (encoder.problem[var].name.clone(), value))
            .collect();
        result.push(decoded);
    }
    Ok(result)
}

#[test]
fn parse_inferred_and_fixed_values() -> Result<(), anyhow::Error> {
    let model = format!(
        "{COMPLETE_NETWORK}
#! perturbation : declare : ctrl
#! perturbation : declare : ctrl : a : ?
#! perturbation : declare : ctrl : b : 0
"
    );
    let problem = problem_from_aeon(&model)?;
    let a = problem.find_variable("a").unwrap();
    let b = problem.find_variable("b").unwrap();
    let entries = problem.get_perturbation("ctrl").unwrap();
    assert_eq!(entries[&a], PerturbationValue::Inferred);
    assert_eq!(entries[&b], PerturbationValue::Fixed(0));
    Ok(())
}

#[test]
fn parse_rejects_malformed_values() {
    for (value, message) in [
        ("??", "is not a number or `?`"),
        ("-1", "is not a number or `?`"),
        ("?x", "is not a number or `?`"),
    ] {
        let model = format!(
            "{COMPLETE_NETWORK}
#! perturbation : declare : ctrl
#! perturbation : declare : ctrl : a : {value}
"
        );
        let Err(err) = problem_from_aeon(&model) else {
            panic!("Value `{value}` must be rejected.");
        };
        assert!(err.to_string().contains(message), "{err}");
    }

    let model = format!(
        "{COMPLETE_NETWORK}
#! perturbation : declare : ctrl
#! perturbation : declare : ctrl : c : ?
"
    );
    let Err(err) = problem_from_aeon(&model) else {
        panic!("Unknown variable must be rejected.");
    };
    assert!(err.to_string().contains("does not exist"), "{err}");
}

#[test]
fn declare_rejects_duplicate_perturbation() -> Result<(), anyhow::Error> {
    let mut problem = problem_from_aeon(COMPLETE_NETWORK)?;
    problem.declare_variable_perturbation("ctrl", BTreeMap::new())?;
    let err = problem
        .declare_variable_perturbation("ctrl", BTreeMap::new())
        .unwrap_err();
    assert!(err.to_string().contains("more than once"), "{err}");
    Ok(())
}

#[test]
fn prepare_rejects_out_of_domain_fixed_value() -> Result<(), anyhow::Error> {
    // Programmatic declarations skip the parser, so `prepare` must check domains.
    let mut problem = problem_from_aeon(COMPLETE_NETWORK)?;
    let a = problem.find_variable("a").unwrap();
    problem.declare_variable_perturbation(
        "ctrl",
        BTreeMap::from([(a, PerturbationValue::Fixed(2))]),
    )?;
    let Err(err) =
        WildTypeEncoder::prepare(problem, true, MonotonicityEncoding::InstantiatedEager, true)
    else {
        panic!("Out-of-domain value must be rejected.");
    };
    assert!(err.to_string().contains("out of bounds"), "{err}");
    Ok(())
}

#[test]
fn boolean_inferred_value_is_forced() -> Result<(), anyhow::Error> {
    // Under `ctrl`, `s` is a fixed point, so `s[a]` equals the clamped value of `a`.
    // Observing `s[a] = 1` therefore forces the value to 1.
    let model = format!(
        "{COMPLETE_NETWORK}
#! state : declare : s
#! perturbation : declare : ctrl
#! perturbation : declare : ctrl : a : ?
#! perturbed : ctrl : state : fixed_point : s :
#! comparison : equal : `s/a` : 1 :
"
    );
    let values = enumerate_values(
        problem_from_aeon(&model)?,
        "ctrl",
        &[BlockingAtom::AllPerturbations],
    )?;
    assert_eq!(values, vec![BTreeMap::from([("a".to_string(), 1)])]);
    Ok(())
}

#[test]
fn boolean_inferred_value_enumerates_both_values() -> Result<(), anyhow::Error> {
    let model = format!(
        "{COMPLETE_NETWORK}
#! state : declare : s
#! perturbation : declare : ctrl
#! perturbation : declare : ctrl : a : ?
#! perturbed : ctrl : state : fixed_point : s :
"
    );
    for projection in [
        BlockingAtom::AllPerturbations,
        BlockingAtom::Perturbation("ctrl".to_string()),
        BlockingAtom::PerturbationVariable("ctrl".to_string(), "a".to_string()),
    ] {
        let values = enumerate_values(problem_from_aeon(&model)?, "ctrl", &[projection])?;
        let distinct = values
            .into_iter()
            .map(|it| it["a"])
            .collect::<BTreeSet<_>>();
        assert_eq!(distinct, BTreeSet::from([0, 1]));
    }
    Ok(())
}

#[test]
fn inferred_value_of_fully_specified_variable() -> Result<(), anyhow::Error> {
    // The wild-type `b` copies `a`. Observing `s[a] = 1` and `s[b] = 0` makes `s` a fixed
    // point only if `b` is clamped to 0.
    let model = r#"
a -?? a
a -> b
$b: a

#! state : declare : s
#! comparison : equal : `s/a` : 1 :
#! comparison : equal : `s/b` : 0 :
#! comparison : equal : `$b/s` : 1 :
#! perturbation : declare : ctrl
#! perturbation : declare : ctrl : b : ?
#! perturbed : ctrl : state : fixed_point : s :
"#;
    let values = enumerate_values(
        problem_from_aeon(model)?,
        "ctrl",
        &[BlockingAtom::AllPerturbations],
    )?;
    assert_eq!(values, vec![BTreeMap::from([("b".to_string(), 0)])]);
    Ok(())
}

#[test]
fn multivalued_inferred_value_respects_domain() -> Result<(), anyhow::Error> {
    // `a` has domain `[1,3]`, and every value in the domain is admissible.
    let rg = RegulatoryGraph::try_from("a -?? b").map_err(anyhow::Error::msg)?;
    let mut problem = InferenceProblem::new();
    let a = problem.declare_variable("a", (1, 3));
    problem.declare_variable("b", (0, 1));
    problem.initialize_regulatory_graph(&rg)?;
    problem.declare_state("s");
    problem.declare_variable_perturbation(
        "ctrl",
        BTreeMap::from([(a, PerturbationValue::Inferred)]),
    )?;
    problem.assert_perturbed_constraint("ctrl", StateIsFixedPoint::new("s"))?;

    let (encoder, solver) =
        prepare_solver_for_exact(problem, false, MonotonicityEncoding::InstantiatedEager)?;
    let iterator =
        InferenceProblemIterator::new(&encoder, solver, &[BlockingAtom::from_str("@*/*")?])?;
    let mut values = BTreeSet::new();
    for model in iterator {
        values.insert(encoder.decode_perturbation("ctrl", &model?)[&a]);
    }
    assert_eq!(values, BTreeSet::from([1, 2, 3]));
    Ok(())
}

#[test]
fn perturbation_blocking_atoms() -> Result<(), anyhow::Error> {
    assert_eq!(
        BlockingAtom::from_str("@*/*")?,
        BlockingAtom::AllPerturbations
    );
    assert_eq!(
        BlockingAtom::from_str("@ctrl/*")?,
        BlockingAtom::Perturbation("ctrl".to_string())
    );
    assert_eq!(
        BlockingAtom::from_str("@ctrl/a")?,
        BlockingAtom::PerturbationVariable("ctrl".to_string(), "a".to_string())
    );
    assert!(BlockingAtom::from_str("@*/a").is_err());

    let model = format!(
        "{COMPLETE_NETWORK}
#! perturbation : declare : ctrl
#! perturbation : declare : ctrl : a : ?
"
    );
    let problem = problem_from_aeon(&model)?;
    BlockingAtom::from_str("@ctrl/a")?.validate(&problem)?;
    assert!(
        BlockingAtom::from_str("@ctrl/b")?
            .validate(&problem)
            .is_err()
    );
    assert!(
        BlockingAtom::from_str("@other/*")?
            .validate(&problem)
            .is_err()
    );
    Ok(())
}
