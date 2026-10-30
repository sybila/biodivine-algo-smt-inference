use crate::bn_inference::constraints::{
    RegulatorIsEssential, RegulatorIsMonotone, StateIsFixedPoint,
};
use crate::bn_inference::integration_tests::{
    for_each_monotonicity_encoding, prepare_solver_for_exact,
};
use crate::bn_inference::{
    BlockingAtom, InferenceProblem, InferenceProblemIterator, PerturbationEntry, PerturbationValue,
    PerturbedElement, ProblemEncoder,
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
) -> Result<Vec<BTreeMap<String, Option<u32>>>, anyhow::Error> {
    enumerate_values_with(
        problem,
        MonotonicityEncoding::InstantiatedEager,
        perturbation,
        projection,
    )
}

/// Same as [`enumerate_values`], but with the given monotonicity encoding.
fn enumerate_values_with(
    problem: InferenceProblem,
    encoding: MonotonicityEncoding,
    perturbation: &str,
    projection: &[BlockingAtom],
) -> Result<Vec<BTreeMap<String, Option<u32>>>, anyhow::Error> {
    let (encoder, solver) = prepare_solver_for_exact(problem, true, encoding)?;
    let iterator = InferenceProblemIterator::new(&encoder, solver, projection)?;
    let mut result = Vec::new();
    for model in iterator {
        let decoded = encoder
            .decode_perturbation(perturbation, &model?)
            .into_iter()
            .map(|(element, value)| (element.name(&encoder.problem), value))
            .collect();
        result.push(decoded);
    }
    Ok(result)
}

/// Negative feedback loop. The regulations force `b = a` and `a = !b`, so the wild type has
/// no fixed point.
const NEGATIVE_LOOP: &str = r#"
a -> b
b -| a
"#;

/// Positive feedback loop. The regulations force `b = a` and `a = b`, so the wild type has
/// the fixed points `00` and `11`.
const POSITIVE_LOOP: &str = r#"
a -> b
b -> a
"#;

/// Count the models unique in `projection`.
fn count_solutions(
    problem: InferenceProblem,
    projection: &[BlockingAtom],
) -> Result<usize, anyhow::Error> {
    let (encoder, solver) =
        prepare_solver_for_exact(problem, true, MonotonicityEncoding::InstantiatedEager)?;
    let mut count = 0;
    for model in InferenceProblemIterator::new(&encoder, solver, projection)? {
        model?;
        count += 1;
    }
    Ok(count)
}

/// Parse the model and run [`ProblemEncoder::prepare`], which validates perturbations.
fn prepare_from_aeon(model: &str) -> Result<ProblemEncoder, anyhow::Error> {
    ProblemEncoder::prepare(
        problem_from_aeon(model)?,
        true,
        MonotonicityEncoding::InstantiatedEager,
        true,
    )
}

// Parsing and validation.

/// `perturbation : <name> : <must|may> : <variable|regulation> : …` is parsed for every mode
/// and kind, and a declared name without entries is valid.
#[test]
fn parse_unified_layout() -> Result<(), anyhow::Error> {
    let model = format!(
        "{COMPLETE_NETWORK}
#! perturbation : declare : ctrl
#! perturbation : declare : empty
#! perturbation : ctrl : must : variable : a : 1
#! perturbation : ctrl : may : variable : b : ?
#! perturbation : ctrl : must : regulation : a : b : 0
#! perturbation : ctrl : may : regulation : b : a : ?
"
    );
    let problem = problem_from_aeon(&model)?;
    let a = problem.find_variable("a").unwrap();
    let b = problem.find_variable("b").unwrap();
    let expected = BTreeMap::from([
        (
            PerturbedElement::Variable(a),
            PerturbationEntry::must(PerturbationValue::Fixed(1)),
        ),
        (
            PerturbedElement::Variable(b),
            PerturbationEntry::may(PerturbationValue::Inferred),
        ),
        (
            PerturbedElement::Regulation {
                regulator: a,
                target: b,
            },
            PerturbationEntry::must(PerturbationValue::Fixed(0)),
        ),
        (
            PerturbedElement::Regulation {
                regulator: b,
                target: a,
            },
            PerturbationEntry::may(PerturbationValue::Inferred),
        ),
    ]);
    assert_eq!(problem.get_perturbation("ctrl"), Some(&expected));
    assert_eq!(problem.get_perturbation("empty"), Some(&BTreeMap::new()));
    Ok(())
}

/// Malformed annotations are rejected while parsing, with a message that names the problem.
#[test]
fn parse_rejects_malformed_perturbations() {
    for (lines, message) in [
        // Names.
        (
            "#! perturbation : declare : ctrl
#! perturbation : declare : ctrl",
            "is declared more than once",
        ),
        (
            "#! perturbation : declare : declare",
            "Perturbation name `declare` is reserved",
        ),
        (
            "#! perturbation : declare : ko-1",
            "Perturbation name `ko-1` must start with a letter or `_`",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : declare : ctrl : a : 1",
            "`perturbation : declare : ctrl` takes no entries",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : other : must : variable : a : 1",
            "`perturbation : other` is not a declared perturbation",
        ),
        // Keys and values at the wrong level.
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : always : variable : a : 1",
            "Unknown key `always` in `perturbation : ctrl`; expected `must` or `may`",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : var : a : 1",
            "Unknown key `var` in `perturbation : ctrl : must`; expected `variable` or `regulation`",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : a",
            "Unexpected value `a` in `perturbation : ctrl`",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : a",
            "Unexpected value `a` in `perturbation : ctrl : must`",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a",
            "Unexpected value `a` in `perturbation : ctrl : must : variable`",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : regulation : a : 1",
            "has value `1` but no target",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a : b : 1",
            "a regulation is listed under `regulation`",
        ),
        // Entries.
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : c : 1",
            "Variable `c` in perturbation `ctrl` does not exist",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : regulation : c : b : 1",
            "Variable `c` in perturbation `ctrl` does not exist",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : regulation : a : c : 1",
            "Variable `c` in perturbation `ctrl` does not exist",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a : ??",
            "is not a number or `?`",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a : -1",
            "is not a number or `?`",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a : ?x",
            "is not a number or `?`",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a : 1
#! perturbation : ctrl : may : variable : a : 0",
            "is listed under both `must` and `may`",
        ),
        // Perturbed blocks.
        (
            "#! perturbation : declare : ctrl
#! perturbed : other : state : fixed_point : t :",
            "`perturbed : other` is not a declared perturbation",
        ),
    ] {
        let model = format!("{COMPLETE_NETWORK}\n{lines}\n");
        let Err(err) = problem_from_aeon(&model) else {
            panic!("Input must be rejected:\n{lines}");
        };
        assert!(err.to_string().contains(message), "{err}");
    }
}

/// `prepare` validates parsed and programmatic perturbations against the network: domains,
/// existing regulations, and regulations that the perturbed output of their target overrides.
#[test]
fn prepare_rejects_invalid_perturbations() -> Result<(), anyhow::Error> {
    for (lines, message) in [
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a : 2",
            "is out of bounds",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : regulation : a : b : 2",
            "is out of bounds",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : regulation : a : a : 1",
            "is not a regulation of the network",
        ),
        (
            "#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : b : 1
#! perturbation : ctrl : must : regulation : a : b : 1",
            "has no effect, because `b` must be perturbed",
        ),
    ] {
        let model = format!("{NEGATIVE_LOOP}\n{lines}\n");
        let Err(err) = prepare_from_aeon(&model) else {
            panic!("Input must be rejected:\n{lines}");
        };
        assert!(err.to_string().contains(message), "{err}");
    }

    // A candidate target is allowed: when it stays unperturbed, its update sees the regulation.
    let model = format!(
        "{NEGATIVE_LOOP}
#! perturbation : declare : ctrl
#! perturbation : ctrl : may : variable : b : 1
#! perturbation : ctrl : must : regulation : a : b : 1
"
    );
    prepare_from_aeon(&model)?;

    // Programmatic declarations skip the parser, so `prepare` must check them as well.
    let mut problem = problem_from_aeon(NEGATIVE_LOOP)?;
    let a = problem.find_variable("a").unwrap();
    problem.declare_perturbation(
        "ctrl",
        BTreeMap::from([(
            PerturbedElement::Variable(a),
            PerturbationEntry::must(PerturbationValue::Fixed(2)),
        )]),
    )?;
    let Err(err) =
        ProblemEncoder::prepare(problem, true, MonotonicityEncoding::InstantiatedEager, true)
    else {
        panic!("Out-of-domain value must be rejected.");
    };
    assert!(err.to_string().contains("out of bounds"), "{err}");
    Ok(())
}

/// The programmatic API rejects invalid perturbation names and regulation constraints under a
/// perturbation (they always apply to the unperturbed network).
#[test]
fn api_rejects_invalid_perturbations() -> Result<(), anyhow::Error> {
    let mut problem = problem_from_aeon(NEGATIVE_LOOP)?;
    let err = problem
        .declare_perturbation("1ko", BTreeMap::new())
        .unwrap_err();
    assert!(
        err.to_string().contains("must start with a letter"),
        "{err}"
    );

    problem.declare_perturbation("ctrl", BTreeMap::new())?;
    let a = problem.find_variable("a").unwrap();
    let b = problem.find_variable("b").unwrap();
    let err = problem
        .assert_perturbed_constraint("ctrl", RegulatorIsEssential::new(b, a))
        .unwrap_err();
    assert!(
        err.to_string()
            .contains("`RegulatorIsEssential` cannot be asserted"),
        "{err}"
    );
    let err = problem
        .assert_perturbed_constraint("ctrl", RegulatorIsMonotone::new_positive(b, a))
        .unwrap_err();
    assert!(
        err.to_string()
            .contains("`RegulatorIsMonotone` cannot be asserted"),
        "{err}"
    );
    Ok(())
}

/// `@…` projection strings parse to perturbation blocking atoms and validate against the
/// listed variables and regulations.
#[test]
fn perturbation_blocking_atoms() -> Result<(), anyhow::Error> {
    let atom = |input: &str| BlockingAtom::from_str(input);
    assert_eq!(atom("@*/*")?, BlockingAtom::AllPerturbations);
    assert_eq!(
        atom("@ctrl/*")?,
        BlockingAtom::Perturbation("ctrl".to_string())
    );
    assert_eq!(
        atom("@ctrl/a")?,
        BlockingAtom::PerturbationVariable("ctrl".to_string(), "a".to_string())
    );
    assert_eq!(
        atom("@ctrl/a->b")?,
        BlockingAtom::PerturbationRegulation("ctrl".to_string(), "a".to_string(), "b".to_string())
    );
    assert!(atom("@*/a").is_err());

    let model = format!(
        "{COMPLETE_NETWORK}
#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a : ?
#! perturbation : ctrl : must : regulation : a : b : ?
"
    );
    let problem = problem_from_aeon(&model)?;
    atom("@ctrl/a")?.validate(&problem)?;
    atom("@ctrl/a->b")?.validate(&problem)?;
    for unlisted in ["@ctrl/b", "@ctrl/b->a", "@ctrl/a->c", "@other/*"] {
        assert!(atom(unlisted)?.validate(&problem).is_err(), "{unlisted}");
    }
    Ok(())
}

// Solver behaviour.

/// State observations under a perturbed fixed point force an inferred `?` value to a single bit.
#[test]
fn boolean_inferred_value_is_forced() -> Result<(), anyhow::Error> {
    // Under `ctrl`, `s` is a fixed point, so `s[a]` equals the perturbed value of `a`.
    // Observing `s[a] = 1` therefore forces the value to 1.
    let model = format!(
        "{COMPLETE_NETWORK}
#! state : declare : s
#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a : ?
#! perturbed : ctrl : state : fixed_point : s :
#! comparison : equal : `s/a` : 1 :
"
    );
    let values = enumerate_values(
        problem_from_aeon(&model)?,
        "ctrl",
        &[BlockingAtom::AllPerturbations],
    )?;
    assert_eq!(values, vec![BTreeMap::from([("a".to_string(), Some(1))])]);
    Ok(())
}

/// Without forcing observations, inferred boolean `a` enumerates both 0 and 1 under `@…` projections.
#[test]
fn boolean_inferred_value_enumerates_both_values() -> Result<(), anyhow::Error> {
    let model = format!(
        "{COMPLETE_NETWORK}
#! state : declare : s
#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : a : ?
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
        assert_eq!(distinct, BTreeSet::from([Some(0), Some(1)]));
    }
    Ok(())
}

/// Inferred perturbation on a fully specified update function is resolved from constraints alone.
#[test]
fn inferred_value_of_fully_specified_variable() -> Result<(), anyhow::Error> {
    // The wild-type `b` copies `a`. Observing `s[a] = 1` and `s[b] = 0` makes `s` a fixed
    // point only if `b` is fixed to 0.
    let model = r#"
a -?? a
a -> b
$b: a

#! state : declare : s
#! comparison : equal : `s/a` : 1 :
#! comparison : equal : `s/b` : 0 :
#! comparison : equal : `$b/s` : 1 :
#! perturbation : declare : ctrl
#! perturbation : ctrl : must : variable : b : ?
#! perturbed : ctrl : state : fixed_point : s :
"#;
    let values = enumerate_values(
        problem_from_aeon(model)?,
        "ctrl",
        &[BlockingAtom::AllPerturbations],
    )?;
    assert_eq!(values, vec![BTreeMap::from([("b".to_string(), Some(0))])]);
    Ok(())
}

/// Inferred multivalued perturbation enumerates every value in the variable's declared domain.
#[test]
fn multivalued_inferred_value_respects_domain() -> Result<(), anyhow::Error> {
    // `a` has domain `[1,3]`, and every value in the domain is admissible.
    let rg = RegulatoryGraph::try_from("a -?? b").map_err(anyhow::Error::msg)?;
    let mut problem = InferenceProblem::new();
    let a = problem.declare_variable("a", (1, 3));
    problem.declare_variable("b", (0, 1));
    problem.initialize_regulatory_graph(&rg)?;
    problem.declare_state("s");
    problem.declare_perturbation(
        "ctrl",
        BTreeMap::from([(
            PerturbedElement::Variable(a),
            PerturbationEntry::must(PerturbationValue::Inferred),
        )]),
    )?;
    problem.assert_perturbed_constraint("ctrl", StateIsFixedPoint::new("s"))?;

    let (encoder, solver) =
        prepare_solver_for_exact(problem, false, MonotonicityEncoding::InstantiatedEager)?;
    let iterator =
        InferenceProblemIterator::new(&encoder, solver, &[BlockingAtom::from_str("@*/*")?])?;
    let mut values = BTreeSet::new();
    for model in iterator {
        values.insert(encoder.decode_perturbation("ctrl", &model?)[&PerturbedElement::Variable(a)]);
    }
    assert_eq!(values, BTreeSet::from([Some(1), Some(2), Some(3)]));
    Ok(())
}

/// A fixed-value candidate must be activated when the wild type has no satisfying fixed point.
#[test]
fn fixed_candidate_must_be_perturbed() -> Result<(), anyhow::Error> {
    // The wild type has no fixed point, so `t` is a fixed point under `ctrl` only if `a`
    // is perturbed. Fixing it to 1 also gives `t[b] = 1`.
    let model = format!(
        "{NEGATIVE_LOOP}
#! state : declare : t
#! perturbation : declare : ctrl
#! perturbation : ctrl : may : variable : a : 1
#! perturbed : ctrl : state : fixed_point : t :
#! comparison : equal : `t/b` : 1 :
"
    );
    let values = enumerate_values(
        problem_from_aeon(&model)?,
        "ctrl",
        &[BlockingAtom::AllPerturbations],
    )?;
    assert_eq!(values, vec![BTreeMap::from([("a".to_string(), Some(1))])]);

    // Fixing `a` to 0 gives `t[b] = 0` instead, and not perturbing it leaves no fixed point.
    let model = model.replace(
        "ctrl : may : variable : a : 1",
        "ctrl : may : variable : a : 0",
    );
    let values = enumerate_values(
        problem_from_aeon(&model)?,
        "ctrl",
        &[BlockingAtom::AllPerturbations],
    )?;
    assert!(values.is_empty());
    Ok(())
}

/// An inferred `?` candidate is activated and valued when perturbation is required for SAT.
#[test]
fn inferred_candidate_must_be_perturbed() -> Result<(), anyhow::Error> {
    // Same as above, but the solver also chooses the value.
    let model = format!(
        "{NEGATIVE_LOOP}
#! state : declare : t
#! perturbation : declare : ctrl
#! perturbation : ctrl : may : variable : a : ?
#! perturbed : ctrl : state : fixed_point : t :
#! comparison : equal : `t/b` : 1 :
"
    );
    let values = enumerate_values(
        problem_from_aeon(&model)?,
        "ctrl",
        &[BlockingAtom::AllPerturbations],
    )?;
    assert_eq!(values, vec![BTreeMap::from([("a".to_string(), Some(1))])]);
    Ok(())
}

/// When wild-type fixed points satisfy perturbed constraints, a candidate decodes as unperturbed.
#[test]
fn candidate_must_stay_unperturbed() -> Result<(), anyhow::Error> {
    // Fixing `a` to 0 contradicts `t[a] = 1`. Unperturbed, `t = 11` is a wild-type fixed point.
    let model = format!(
        "{POSITIVE_LOOP}
#! state : declare : t
#! perturbation : declare : ctrl
#! perturbation : ctrl : may : variable : a : 0
#! perturbed : ctrl : state : fixed_point : t :
#! comparison : equal : `t/a` : 1 :
"
    );
    let values = enumerate_values(
        problem_from_aeon(&model)?,
        "ctrl",
        &[BlockingAtom::AllPerturbations],
    )?;
    assert_eq!(values, vec![BTreeMap::from([("a".to_string(), None)])]);
    Ok(())
}

/// An unperturbed candidate with a free inferred value must not multiply enumerated solutions.
#[test]
fn unperturbed_candidate_value_adds_no_duplicates() -> Result<(), anyhow::Error> {
    // Under `ctrl`, `t` and `u` are fixed points that differ in `a`. A perturbation gives both the
    // same value, so `a` must stay unperturbed. Its inferred value is then free, but it must not
    // multiply the enumerated solutions.
    let model = format!(
        "{POSITIVE_LOOP}
#! state : declare : t
#! state : declare : u
#! perturbation : declare : ctrl
#! perturbation : ctrl : may : variable : a : ?
#! perturbed : ctrl : state : fixed_point : t :
#! perturbed : ctrl : state : fixed_point : u :
#! comparison : equal : `t/a` : 1 :
#! comparison : equal : `u/a` : 0 :
"
    );
    let values = enumerate_values(
        problem_from_aeon(&model)?,
        "ctrl",
        &[BlockingAtom::AllPerturbations],
    )?;
    assert_eq!(values, vec![BTreeMap::from([("a".to_string(), None)])]);
    Ok(())
}

/// Candidate enumeration count should equal perturbed plus unperturbed counts (no extra function points).
#[test]
#[ignore = "unused function points are not filtered yet; see TODOs on extract_function_points_batch and unique_fn_applications"]
fn perturbed_candidate_adds_no_unused_function_points() -> Result<(), anyhow::Error> {
    // A candidate splits the solutions into the perturbed ones (as if `a` was declared) and the
    // unperturbed ones (as if `ctrl` was empty). When `a` is perturbed, `f_a(u)` still appears in
    // `ite(selector, 1, f_a(u))`, but its value does not matter and must not be enumerated.
    //
    // Ignored until decode/enumeration skip function points the model does not depend on.
    let model = |perturbation: &str| {
        format!(
            "{COMPLETE_NETWORK}
#! state : declare : u
#! perturbation : declare : ctrl
{perturbation}
#! perturbed : ctrl : state : fixed_point : u :
"
        )
    };
    let projection = [BlockingAtom::AllFunctions, BlockingAtom::AllPerturbations];
    let count = |perturbation: &str| -> Result<usize, anyhow::Error> {
        count_solutions(problem_from_aeon(&model(perturbation))?, &projection)
    };

    let perturbed = count("#! perturbation : ctrl : must : variable : a : 1")?;
    let unperturbed = count("")?;
    let candidate = count("#! perturbation : ctrl : may : variable : a : 1")?;
    assert_eq!(candidate, perturbed + unperturbed);
    Ok(())
}

/// Negative loop: the wild type has no fixed point. Replacing `a` by 1 in `f_b` gives
/// `f_b = 1`, so `t = {a: 0, b: 1}` is the only fixed point under `ctrl`.
#[test]
fn regulation_knockout_creates_fixed_point() -> Result<(), anyhow::Error> {
    let model = |regulation: &str| {
        format!(
            "{NEGATIVE_LOOP}
#! state : declare : t
#! perturbation : declare : ctrl
{regulation}
#! perturbed : ctrl : state : fixed_point : t :
"
        )
    };
    for_each_monotonicity_encoding(|encoding| {
        let problem = problem_from_aeon(&model(
            "#! perturbation : ctrl : must : regulation : a : b : 1",
        ))?;
        let (encoder, solver) = prepare_solver_for_exact(problem, true, encoding)?;
        let mut states = Vec::new();
        for model in InferenceProblemIterator::new(&encoder, solver, &[BlockingAtom::AllStates])? {
            states.push(encoder.decode_state("t", &model?));
        }
        let a = encoder.problem.find_variable("a").unwrap();
        let b = encoder.problem.find_variable("b").unwrap();
        anyhow::ensure!(
            states == vec![BTreeMap::from([(a, 0), (b, 1)])],
            "{states:?}"
        );

        // Without the regulation perturbation, there is no fixed point.
        let problem = problem_from_aeon(&model(""))?;
        let (_encoder, mut solver) = prepare_solver_for_exact(problem, true, encoding)?;
        anyhow::ensure!(
            solver.check()?.is_none(),
            "the wild type must have no fixed point"
        );
        Ok(())
    })
}

/// Replacing `a` by `v` in `f_b` gives `t[b] = v` and `t[a] = !v`. Observing `t[a] = 0`
/// forces `v = 1`.
#[test]
fn inferred_regulation_value_is_forced() -> Result<(), anyhow::Error> {
    let model = format!(
        "{NEGATIVE_LOOP}
#! state : declare : t
#! perturbation : declare : ctrl
#! perturbation : ctrl : must : regulation : a : b : ?
#! perturbed : ctrl : state : fixed_point : t :
#! comparison : equal : `t/a` : 0 :
"
    );
    for_each_monotonicity_encoding(|encoding| {
        let values = enumerate_values_with(
            problem_from_aeon(&model)?,
            encoding,
            "ctrl",
            &[BlockingAtom::AllPerturbations],
        )?;
        anyhow::ensure!(
            values == vec![BTreeMap::from([("a -> b".to_string(), Some(1))])],
            "{values:?}"
        );
        Ok(())
    })
}

/// The wild type has no fixed point, so the regulation candidate must be perturbed.
#[test]
fn regulation_candidate_must_be_perturbed() -> Result<(), anyhow::Error> {
    let model = format!(
        "{NEGATIVE_LOOP}
#! state : declare : t
#! perturbation : declare : ctrl
#! perturbation : ctrl : may : regulation : a : b : 1
#! perturbed : ctrl : state : fixed_point : t :
"
    );
    for_each_monotonicity_encoding(|encoding| {
        let values = enumerate_values_with(
            problem_from_aeon(&model)?,
            encoding,
            "ctrl",
            &[BlockingAtom::AllPerturbations],
        )?;
        anyhow::ensure!(
            values == vec![BTreeMap::from([("a -> b".to_string(), Some(1))])],
            "{values:?}"
        );
        Ok(())
    })
}

/// Positive loop: replacing `a` by 0 in `f_b` gives `t[b] = 0`, which contradicts `t[b] = 1`.
/// Unperturbed, `t = 11` is a wild-type fixed point.
#[test]
fn regulation_candidate_must_stay_unperturbed() -> Result<(), anyhow::Error> {
    let model = format!(
        "{POSITIVE_LOOP}
#! state : declare : t
#! perturbation : declare : ctrl
#! perturbation : ctrl : may : regulation : a : b : 0
#! perturbed : ctrl : state : fixed_point : t :
#! comparison : equal : `t/b` : 1 :
"
    );
    for_each_monotonicity_encoding(|encoding| {
        let values = enumerate_values_with(
            problem_from_aeon(&model)?,
            encoding,
            "ctrl",
            &[BlockingAtom::AllPerturbations],
        )?;
        anyhow::ensure!(
            values == vec![BTreeMap::from([("a -> b".to_string(), None)])],
            "{values:?}"
        );
        Ok(())
    })
}

/// A regulation perturbation also rewrites the argument of a fully specified update function.
#[test]
fn regulation_of_fully_specified_target() -> Result<(), anyhow::Error> {
    let model = r#"
a -> b
b -| a
$a: !b
$b: a

#! state : declare : t
#! perturbation : declare : ctrl
#! perturbation : ctrl : must : regulation : a : b : 1
#! perturbed : ctrl : state : fixed_point : t :
"#;
    let problem = problem_from_aeon(model)?;
    let (encoder, solver) =
        prepare_solver_for_exact(problem, true, MonotonicityEncoding::InstantiatedEager)?;
    let mut states = Vec::new();
    for model in InferenceProblemIterator::new(&encoder, solver, &[BlockingAtom::AllStates])? {
        states.push(encoder.decode_state("t", &model?));
    }
    let a = encoder.problem.find_variable("a").unwrap();
    let b = encoder.problem.find_variable("b").unwrap();
    assert_eq!(states, vec![BTreeMap::from([(a, 0), (b, 1)])]);
    Ok(())
}

/// An inferred value of a multivalued regulator ranges over the regulator's domain.
#[test]
fn multivalued_regulator_value_respects_domain() -> Result<(), anyhow::Error> {
    let rg = RegulatoryGraph::try_from("a -?? b").map_err(anyhow::Error::msg)?;
    let mut problem = InferenceProblem::new();
    let a = problem.declare_variable("a", (1, 3));
    let b = problem.declare_variable("b", (0, 1));
    problem.initialize_regulatory_graph(&rg)?;
    problem.declare_state("t");
    let element = PerturbedElement::Regulation {
        regulator: a,
        target: b,
    };
    problem.declare_perturbation(
        "ctrl",
        BTreeMap::from([(
            element,
            PerturbationEntry::must(PerturbationValue::Inferred),
        )]),
    )?;
    problem.assert_perturbed_constraint("ctrl", StateIsFixedPoint::new("t"))?;

    let (encoder, solver) =
        prepare_solver_for_exact(problem, false, MonotonicityEncoding::InstantiatedEager)?;
    let iterator =
        InferenceProblemIterator::new(&encoder, solver, &[BlockingAtom::from_str("@*/*")?])?;
    let mut values = BTreeSet::new();
    for model in iterator {
        values.insert(encoder.decode_perturbation("ctrl", &model?)[&element]);
    }
    assert_eq!(values, BTreeSet::from([Some(1), Some(2), Some(3)]));
    Ok(())
}
