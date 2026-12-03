//! The legacy JSON annotations `#! fix` and `#! trap`. Valid `#! trap` input is covered by the
//! example model `legacy-json-trap.aeon` in `trap_spaces.rs`.

use crate::bn_inference::integration_tests::{
    prepare_solver_for_enumeration, prepare_solver_for_exact, problem_from_aeon,
};
use crate::bn_inference::{BlockingAtom, SpaceValue};
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use std::str::FromStr;

/// Test that `#! fix` declares a fixed-point state with the listed values.
#[test]
fn json_fixed_points_are_read() -> Result<(), anyhow::Error> {
    // The regulations force `a = b`, so the fixed point with `a = 1` is `11`.
    let problem = problem_from_aeon("a -> b\nb -> a\n#!fix:s:#`{\"a\": 1}`#\n")?;
    let (encoder, mut solver) =
        prepare_solver_for_exact(problem, true, MonotonicityEncoding::InstantiatedEager)?;
    let model = solver.check()?.expect("The problem must be satisfiable.");
    let state = encoder.decode_state("s", &model);
    assert_eq!(Vec::from_iter(state.into_values()), vec![1, 1]);
    Ok(())
}

/// Test that a numbered space (`trap : 1`, as in the benchmark data) is read, and can be
/// projected (`#1/*`).
#[test]
fn numbered_json_trap_spaces_are_read() -> Result<(), anyhow::Error> {
    let problem = problem_from_aeon("a -?? a\n#!trap:1:#`{\"a\": \"1\"}`#\n")?;
    let projection = [BlockingAtom::from_str("#1/*")?];
    let encoding = MonotonicityEncoding::InstantiatedEager;
    let (encoder, mut solver) =
        prepare_solver_for_enumeration(problem, true, encoding, &projection)?;
    let model = solver.check()?.expect("The problem must be satisfiable.");
    let space = encoder.decode_space("1", &model);
    assert_eq!(
        Vec::from_iter(space.into_values()),
        vec![Some(SpaceValue::One)]
    );
    Ok(())
}

/// Test that malformed annotations are rejected: `#! trap` with a wrong space value, without a
/// space name, or under a perturbation (only native annotations support perturbations there),
/// and `#! fix` with an unknown variable or under a perturbation.
#[test]
fn malformed_json_annotations_are_rejected() {
    for annotation in [
        "#!trap:ts:#`{\"a\": 2}`#",
        "#!trap:#`{\"a\": 0}`#",
        "#!perturbation:declare:p\n#!perturbed:p:trap:ts:#`{\"a\": 0}`#",
        "#!fix:s:#`{\"x\": 1}`#",
        "#!perturbation:declare:p\n#!perturbed:p:fix:s:#`{\"a\": 0}`#",
    ] {
        let model = format!("a -?? a\n{annotation}\n");
        assert!(
            problem_from_aeon(&model).is_err(),
            "`{annotation}` must be rejected"
        );
    }
}
