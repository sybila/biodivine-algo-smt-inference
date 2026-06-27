use assert_cmd::Command;
use predicates::prelude::*;
use predicates::str::{contains, ends_with};

// Simple end-to-end tests for trap-space inference using the quantified solver encoding
// (trap-space specifications are not yet supported by the instantiated solver).

// Since trap spaces are work in progress, we only test the simplest cases for now, with
// more complex cases to come later.

/// Helper function to create a command for the quantified solver for trap space inference.
fn trap_solver() -> Command {
    let mut command = Command::cargo_bin("inference_problem_solver").unwrap();
    command.arg("--solver=quantified-individual");
    command
}

#[test]
fn run_trap_inference_simple_trap() {
    trap_solver()
        .arg("data/example_trap_space/simple-trap.aeon")
        .assert()
        .success()
        .stdout(ends_with("1\n"));
}

#[test]
fn run_trap_inference_two_trap_monotone() {
    trap_solver()
        .arg("data/example_trap_space/two-trap-monotone.aeon")
        .assert()
        .success()
        .stdout(ends_with("1\n"));
}

#[test]
fn run_trap_inference_fully_spec_fp() {
    trap_solver()
        .arg("data/example_trap_space/fully-spec-fp.aeon")
        .assert()
        .success()
        .stdout(ends_with("1\n"));
}

#[test]
fn run_trap_inference_fully_spec_trap_hierarchy() {
    trap_solver()
        .arg("--solutions=100")
        .arg("data/example_trap_space/fully-spec-trap-hierarchy.aeon")
        .assert()
        .success()
        .stdout(contains("Solution #1"))
        .stdout(contains("Solution #2").not())
        .stdout(ends_with("1\n"));
}

#[test]
fn run_trap_inference_trap_hierarchy() {
    trap_solver()
        .arg("--solutions=100")
        .arg("data/example_trap_space/trap-hierarchy.aeon")
        .assert()
        .success()
        .stdout(contains("Solution #1"))
        .stdout(contains("Solution #2").not())
        .stdout(ends_with("1\n"));
}

#[test]
fn run_trap_inference_fully_spec_constraint_combination() {
    trap_solver()
        .arg("--solutions=100")
        .arg("data/example_trap_space/fully-spec-constraint-combination.aeon")
        .assert()
        .success()
        .stdout(contains("Solution #1"))
        .stdout(contains("Solution #2").not())
        .stdout(ends_with("1\n"));
}

#[test]
fn run_trap_inference_fully_spec_fp_unsat() {
    trap_solver()
        .arg("data/example_trap_space/fully-spec-fp-unsat.aeon")
        .assert()
        .success()
        .stdout(ends_with("0\n"));
}

#[test]
fn run_trap_inference_fully_spec_unsat() {
    trap_solver()
        .arg("data/example_trap_space/fully-spec-unsat.aeon")
        .assert()
        .success()
        .stdout(ends_with("0\n"));
}

#[test]
fn run_trap_inference_monotone_unsat() {
    trap_solver()
        .arg("data/example_trap_space/monotone-unsat.aeon")
        .assert()
        .success()
        .stdout(ends_with("0\n"));
}
