use assert_cmd::Command;
use predicates::prelude::*;
use predicates::str::{contains, ends_with};

// Simple end-to-end tests for trap-space inference, always run with both types of encodings
// (quantified-individual and instantiated-eager solvers).

// Since trap spaces are work in progress, we only test the simplest cases for now, with
// more complex cases to come later.

/// Helper function to create a command for the quantified solver for trap space inference.
fn quantified_solver() -> Command {
    let mut command = Command::cargo_bin("inference_problem_solver").unwrap();
    command.arg("--solver=quantified-individual");
    command
}

/// Helper function to create a command for the instantiated solver for trap space inference.
fn instantiated_solver() -> Command {
    let mut command = Command::cargo_bin("inference_problem_solver").unwrap();
    command.arg("--solver=instantiated-eager");
    command
}

/// Run the same trap inference problem with both solvers and apply stdout assertions.
fn assert_both_solvers<F>(file: &str, configure: impl Fn(&mut Command), assert_stdout: F)
where
    F: Fn(assert_cmd::assert::Assert) -> assert_cmd::assert::Assert,
{
    for mut solver in [quantified_solver(), instantiated_solver()] {
        configure(&mut solver);
        assert_stdout(solver.arg(file).assert().success());
    }
}

/// Expect SAT: the last stdout line is `1`.
fn assert_sat(file: &str) {
    assert_both_solvers(file, |_| {}, |assert| assert.stdout(ends_with("1\n")));
}

/// Expect UNSAT: the last stdout line is `0`.
fn assert_unsat(file: &str) {
    assert_both_solvers(file, |_| {}, |assert| assert.stdout(ends_with("0\n")));
}

/// Expect exactly `n` enumerated solutions (up to `max_solutions` requested).
///
/// Solution count is inferred from `=== Solution #k ===` headers, not from the final line
/// (which only reports SAT/UNSAT).
fn assert_enumerated_solutions(file: &str, n: usize, max_solutions: usize) {
    assert_both_solvers(
        file,
        |cmd| {
            cmd.arg(format!("--solutions={max_solutions}"));
        },
        |assert| {
            assert.stdout(
                ends_with("1\n")
                    .and(contains(format!("Solution #{n}")))
                    .and(contains(format!("Solution #{}", n + 1)).not()),
            )
        },
    );
}

#[test]
fn run_trap_inference_simple_trap() {
    assert_sat("data/example_trap_space/simple-trap.aeon");
}

#[test]
fn run_trap_inference_two_trap_monotone() {
    assert_sat("data/example_trap_space/two-trap-monotone.aeon");
}

#[test]
fn run_trap_inference_fully_spec_fp() {
    assert_sat("data/example_trap_space/fully-spec-fp.aeon");
}

#[test]
fn run_trap_inference_fully_spec_3v_trap_hierarchy() {
    assert_enumerated_solutions(
        "data/example_trap_space/fully-spec-3v-trap-hierarchy.aeon",
        1,
        100,
    );
}

#[test]
fn run_trap_inference_3v_trap_hierarchy() {
    assert_enumerated_solutions("data/example_trap_space/3v-trap-hierarchy.aeon", 1, 100);
}

#[test]
fn run_trap_inference_fully_spec_4v_trap_hierarchy() {
    assert_enumerated_solutions(
        "data/example_trap_space/fully-spec-4v-trap-hierarchy.aeon",
        1,
        100,
    );
}

#[test]
fn run_trap_inference_4v_trap_hierarchy() {
    assert_sat("data/example_trap_space/4v-trap-hierarchy.aeon");
}

#[test]
fn run_trap_inference_fully_spec_constraint_combination() {
    assert_enumerated_solutions(
        "data/example_trap_space/fully-spec-constraint-combination.aeon",
        1,
        100,
    );
}

#[test]
fn run_trap_inference_fully_spec_fp_unsat() {
    assert_unsat("data/example_trap_space/fully-spec-fp-unsat.aeon");
}

#[test]
fn run_trap_inference_fully_spec_unsat() {
    assert_unsat("data/example_trap_space/fully-spec-unsat.aeon");
}

#[test]
fn run_trap_inference_monotone_unsat() {
    assert_unsat("data/example_trap_space/monotone-unsat.aeon");
}

#[test]
fn run_trap_inference_monotone_unsat2() {
    assert_unsat("data/example_trap_space/monotone-unsat2.aeon");
}

#[test]
fn run_trap_inference_conflicting_traps_unsat() {
    assert_unsat("data/example_trap_space/conflicting-traps-unsat.aeon");
}

#[test]
fn run_trap_inference_conflicting_traps_mono_unsat() {
    assert_unsat("data/example_trap_space/conflicting-traps-mono-unsat.aeon");
}
