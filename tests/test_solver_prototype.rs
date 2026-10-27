use assert_cmd::Command;
use predicates::prelude::*;
use predicates::str::{contains, ends_with};

// End-to-end tests for `solver_prototype`, copied from `test_inference_solver.rs`
// where the old exact and weighted binaries apply.

#[test]
fn run_inference_enumerate_states() {
    // If we only enumerate `s1`, we should get 8 solutions.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/three-state-cycle.aeon")
        .arg("--solutions=200")
        .arg("--print-state-valuations")
        .arg("--projection=s1/*")
        .assert()
        .success()
        .stdout(contains("Solution #8").and(contains("Solution #9").not()));

    // If we enumerate `s1` and `s2`, we should get 8*4=32 solutions.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/three-state-cycle.aeon")
        .arg("--solutions=200")
        .arg("--print-state-valuations")
        .arg("--projection=s1/*")
        .arg("--projection=s2/*")
        .assert()
        .success()
        .stdout(contains("Solution #32").and(contains("Solution #33").not()));
}

#[test]
fn run_inference_enumerate_functions() {
    // In this model, there are two ways to get the fixed-points: identity and negation.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/two-fixed-points.aeon")
        .arg("--solutions=200")
        .arg("--print-update-rules")
        .arg("--projection=$*")
        .assert()
        .success()
        .stdout(contains("Solution #2").and(contains("Solution #3").not()))
        .stdout(contains("1 <- (x_0 == 1);").and(contains("1 <- (x_0 == 0);")));
}

#[test]
fn run_inference_toy_model_4v_fully_specified() {
    // Run the test on a fully specified 4-variable model with activations only.
    // The model has three fixed points '0000', '0100', '1111'.
    // The specification requires two fixed points '0110' (fp_1) and '0001' (fp_2).
    // Exact inference should fail. Pin `hard` so soft weights are required.

    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/toy_models/4v-activ-fully-spec.aeon")
        .arg("--soft-constraint-strategy=hard")
        .assert()
        .success()
        .stdout(ends_with("0\n"));
}

#[test]
fn run_inference_toy_model_4v_enforced() {
    // Same 4v model: `enforced` should SAT with penalty bounds `[Some(1), Some(1)]`.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/toy_models/4v-activ-fully-spec.aeon")
        .arg("--soft-constraint-strategy=enforced")
        .assert()
        .success()
        .stdout(ends_with("1\n"))
        .stdout(contains("[Some(1), Some(1)]"));
}

#[test]
fn run_inference_toy_model_4v_forbidden_rejects_softs() {
    // The 4v specification wraps fixed-point constraints as soft (`weight` / `priority_class`).
    // Default `forbidden` (and the explicit flag) must fail before a solver is built.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/toy_models/4v-activ-fully-spec.aeon")
        .assert()
        .failure()
        .stderr(contains("FORBIDDEN"));

    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/toy_models/4v-activ-fully-spec.aeon")
        .arg("--soft-constraint-strategy=forbidden")
        .assert()
        .failure()
        .stderr(contains("FORBIDDEN"));
}

#[test]
fn run_inference_perturbed_sat() {
    // Two perturbations force three distinct state valuations across two solutions.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/perturbation-sat.aeon")
        .arg("--solutions=20")
        .arg("--print-state-valuations")
        .arg("--projection=*/*")
        .assert()
        .success()
        .stdout(contains("Solution #2").and(contains("Solution #3").not()))
        .stdout(
            contains("{\"a\": 1, \"b\": 0}")
                .and(contains("{\"a\": 1, \"b\": 1}"))
                .and(contains("{\"a\": 0, \"b\": 0}")),
        );
}

#[test]
fn run_inference_perturbed_unsat() {
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/perturbation-unsat.aeon")
        .arg("--solutions=20")
        .arg("--print-state-valuations")
        .arg("--projection=*/*")
        .assert()
        .success()
        .stdout(contains("Solution").not())
        .stdout(ends_with("0\n"));
}
