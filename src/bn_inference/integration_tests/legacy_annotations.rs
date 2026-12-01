//! The legacy JSON annotations `#! fix` and `#! trap`. Valid `#! trap` input is covered by the
//! example model `legacy-json-trap.aeon` in `trap_spaces.rs`.

use crate::bn_inference::integration_tests::{prepare_solver_for_exact, problem_from_aeon};
use crate::smt_solver::extensions::monotonicity::MonotonicityEncoding;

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
