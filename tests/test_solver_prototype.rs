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
        .stdout(contains("1 <- (b == 1)").and(contains("1 <- (b == 0)")));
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
    // Same 4v model: `enforced` should SAT with penalty bounds `[1, 1]`.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/toy_models/4v-activ-fully-spec.aeon")
        .arg("--soft-constraint-strategy=enforced")
        .arg("--print-soft-constraints")
        .assert()
        .success()
        .stdout(ends_with("1\n"))
        .stdout(contains("Z3 bounds [1, 1]"));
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
            contains("fix1: a = 1, b = 0")
                .and(contains("fix1: a = 1, b = 1"))
                .and(contains("fix2: a = 0, b = 0")),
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

#[test]
fn run_inference_perturbed_inferred_values() {
    // Only fixing `a` to 1 makes `t` a fixed point with `b` active, so enumeration
    // stops after one solution, both for the `@` projection and for the default one.
    for projection in [Some("--projection=@*/*"), None] {
        let mut command = Command::cargo_bin("solver_prototype").unwrap();
        command
            .arg("data/example_simple/perturbation-inferred.aeon")
            .arg("--solutions=20")
            .arg("--print-perturbations")
            .arg("--print-state-valuations");
        if let Some(projection) = projection {
            command.arg(projection);
        }
        command
            .assert()
            .success()
            .stdout(contains("Solution #1").and(contains("Solution #2").not()))
            .stdout(contains("ctrl: a = 1"))
            .stdout(contains("t: a = 1, b = 1"));
    }
}

#[test]
fn run_inference_perturbed_inferred_values_unsat_with_hard_conflict() {
    // The weighted variant has two conflicting goals. As hard constraints, no
    // value of `a` satisfies both.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/perturbation-inferred-weighted.aeon")
        .arg("--soft-constraint-strategy=hard")
        .assert()
        .success()
        .stdout(ends_with("0\n"));
}

#[test]
fn run_inference_perturbed_inferred_soft_constraints() {
    // Fixing `a` to 1 violates only the weight-1 goal, fixing it to 0 only the weight-2
    // goal, so the optimum is `a = 1` with penalty 1. Reporting must evaluate the goals with
    // the same inferred value.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/perturbation-inferred-weighted.aeon")
        .arg("--soft-constraint-strategy=enforced")
        .arg("--print-soft-constraints")
        .arg("--print-perturbations")
        .arg("--print-state-valuations")
        .assert()
        .success()
        .stdout(contains("ctrl: a = 1"))
        .stdout(contains("t: a = 1, b = 1, c = 0"))
        .stdout(contains("class 0: penalty 1 of 3"))
        .stdout(ends_with("1\n"));
}

#[test]
fn run_inference_perturbed_candidates() {
    // Four interventions on the candidates `a` and `c` activate `b` (see the model comments).
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/perturbation-candidate.aeon")
        .arg("--solutions=20")
        .arg("--print-perturbations")
        .arg("--projection=@*/*")
        .assert()
        .success()
        .stdout(contains("Solution #4").and(contains("Solution #5").not()))
        .stdout(
            contains("ctrl: a = unperturbed, c = 1")
                .and(contains("ctrl: a = 0, c = 1"))
                .and(contains("ctrl: a = 1, c = unperturbed"))
                .and(contains("ctrl: a = 1, c = 1")),
        );
}

#[test]
fn run_inference_perturbed_regulations() {
    // Four interventions on the regulations `a -> b` and `b -> a` make `t` a fixed point with
    // `b` active (see the model comments).
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/perturbation-regulation.aeon")
        .arg("--solutions=20")
        .arg("--print-perturbations")
        .arg("--projection=@*/*")
        .assert()
        .success()
        .stdout(contains("Solution #4").and(contains("Solution #5").not()))
        .stdout(
            contains("ctrl: a -> b = unperturbed, b -> a = 0")
                .and(contains("ctrl: a -> b = 1, b -> a = unperturbed"))
                .and(contains("ctrl: a -> b = 1, b -> a = 0"))
                .and(contains("ctrl: a -> b = 1, b -> a = 1")),
        );
}

#[test]
fn run_inference_rejects_zero_solutions() {
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("data/example_simple/two-fixed-points.aeon")
        .arg("--solutions=0")
        .assert()
        .failure()
        .stderr(contains("the number of solutions must be at least 1"));
}

#[test]
fn run_inference_enumerate_functions_with_each_point_blocking_strategy() {
    // The 3-cycle has 60 distinct networks (by brute force over all 64 networks and 8 initial
    // states). Every strategy reports each combination of update functions at most once, so it
    // can never report more than 60 solutions when projecting on functions.
    for fn_point_blocking_strategy in ["all", "exclude-blocks", "first-pre-check"] {
        Command::cargo_bin("solver_prototype")
            .unwrap()
            .arg("data/example_simple/three-state-cycle.aeon")
            .arg("--solutions=200")
            .arg("--projection=$*")
            .arg(format!(
                "--fn-point-blocking-strategy={fn_point_blocking_strategy}"
            ))
            .assert()
            .success()
            .stdout(contains("Solution #1").and(contains("Solution #61").not()));
    }
}

#[test]
fn run_inference_rejects_soft_enumeration_without_optimization() {
    // Enumeration by soft constraints and of optimal solutions needs optimization (`enforced`).
    for option in ["--projection=%soft", "--optimal-only"] {
        Command::cargo_bin("solver_prototype")
            .unwrap()
            .arg("data/example_weighted/prefer-fixed-point.aeon")
            .arg("--soft-constraint-strategy=hard")
            .arg("--solutions=5")
            .arg(option)
            .assert()
            .failure()
            .stderr(contains("requires the `enforced` soft constraint strategy"));
    }
}

#[test]
fn run_inference_all_fixed_points() {
    // Fully specified networks: the property folds to a constant, so these check the
    // parsing and the CLI end to end. `perturbed-sat` checks a perturbed property.
    for (model, expected) in [
        ("all-fixed-points-sat", "1\n"),
        ("all-fixed-points-unsat", "0\n"),
        ("all-fixed-points-perturbed-sat", "1\n"),
        // Uninterpreted functions and a knockout.
        ("all-fixed-points-perturbed-inferred", "1\n"),
    ] {
        Command::cargo_bin("solver_prototype")
            .unwrap()
            .arg(format!("data/example_simple/{model}.aeon"))
            .arg("--cegar-max-cex-per-prop-per-round=1")
            .assert()
            .success()
            .stdout(ends_with(expected));
    }
}

#[test]
fn run_inference_all_fixed_points_soft() {
    // A soft property: the optimum has one violating fixed point (weight 3), and the class
    // penalty includes the property's lemmas, in agreement with the Z3 bounds.
    let model = "data/example_simple/all-fixed-points-soft.aeon";
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg(model)
        .arg("--soft-constraint-strategy=enforced")
        .arg("--print-soft-constraints")
        .assert()
        .success()
        .stdout(contains("class 0: penalty 3 of").and(contains("Z3 bounds [3, 3]")))
        .stdout(contains(
            "soft all_fixed_points details (weights already included above):\n    a_on: 1 violating fixed point(s)",
        ));

    // As hard lemmas, the property cannot hold (`s` is a violating fixed point).
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg(model)
        .arg("--soft-constraint-strategy=hard")
        .assert()
        .success()
        .stdout(ends_with("0\n"));

    // The default strategy (`forbidden`) rejects it.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg(model)
        .assert()
        .failure()
        .stderr(contains("FORBIDDEN"));
}

// Trap spaces: the example models in `data/example_trap_space/` (see its readme), under every
// `--solver` encoding.

const TRAP_SPACE_SOLVERS: [&str; 4] = [
    "instantiated-eager",
    "instantiated-lazy",
    "quantified-individual",
    "quantified-merge",
];

/// Run `solver_prototype` on a model from `data/example_trap_space/` with every encoding and the
/// given arguments. Check the stdout using `assert_stdout` function (e.g. to check the SAT/UNSAT
/// status).
fn assert_trap_space_example(
    model: &str,
    args: &[&str],
    assert_stdout: impl Fn(assert_cmd::assert::Assert) -> assert_cmd::assert::Assert,
) {
    for solver in TRAP_SPACE_SOLVERS {
        let assert = Command::cargo_bin("solver_prototype")
            .unwrap()
            .arg(format!("--solver={solver}"))
            .args(args)
            .arg(format!("data/example_trap_space/{model}.aeon"))
            .assert()
            .success();
        assert_stdout(assert);
    }
}

#[test]
/// Test that some example models in `data/example_trap_space/` finish with the
/// correct SAT/UNSAT status.
fn run_trap_space_examples() {
    let models = [
        ("simple-trap", "1\n"),
        ("two-trap-monotone", "1\n"),
        ("legacy-json-trap", "1\n"),
        ("update-function-on-space", "1\n"),
        ("update-function-on-space-network", "1\n"),
        ("fully-spec-fp", "1\n"),
        ("4v-trap-hierarchy", "1\n"),
        ("3v-trap-hierarchy", "1\n"),
        ("fully-spec-3v-trap-hierarchy", "1\n"),
        ("fully-spec-4v-trap-hierarchy", "1\n"),
        ("fully-spec-constraint-combination", "1\n"),
        ("fully-spec-fp-unsat", "0\n"),
        ("fully-spec-unsat", "0\n"),
        ("monotone-unsat", "0\n"),
        ("monotone-unsat2", "0\n"),
        ("perturbed-trap", "1\n"),
        ("perturbed-trap-candidate", "1\n"),
        ("perturbed-trap-unsat", "0\n"),
        ("conflicting-traps-unsat", "0\n"),
        ("conflicting-traps-mono-unsat", "0\n"),
    ];
    for (model, result) in models {
        assert_trap_space_example(model, &[], |assert| assert.stdout(ends_with(result)));
    }
}

/// Test that the network forced by the trap spaces of `3v-trap-hierarchy` is printed:
/// `x = x`, `y = x`, and `z = y`.
#[test]
fn run_trap_space_example_forced_network() {
    // On a Boolean argument, the rule can be printed as `>= 1` or `== 1`.
    let rule = |target: &str, regulator: &str| {
        let header = format!("{target}({regulator}):\n    1 <- ");
        contains(format!("{header}({regulator} >= 1)\n"))
            .or(contains(format!("{header}({regulator} == 1)\n")))
    };
    assert_trap_space_example("3v-trap-hierarchy", &["--print-update-rules"], |assert| {
        assert
            .stdout(ends_with("1\n"))
            .stdout(rule("x", "x"))
            .stdout(rule("y", "x"))
            .stdout(rule("z", "y"))
    });
}

/// Test that the update function forced by `update-function-on-space` is printed: `v = a`.
#[test]
fn run_trap_space_example_update_function_on_space() {
    assert_trap_space_example(
        "update-function-on-space",
        &["--print-update-rules"],
        |assert| {
            let header = "v(a):\n    1 <- ";
            assert.stdout(ends_with("1\n")).stdout(
                contains(format!("{header}(a >= 1)\n")).or(contains(format!("{header}(a == 1)\n"))),
            )
        },
    );
}

#[test]
/// With the (default) bias towards `*`, the first solution of this example has `*` for every
/// space variable that allows it. The bias is a heuristic, so a change in Z3 or in the encoding
/// can potentially break this test without a bug.
fn run_trap_space_example_bias_to_any() {
    assert_trap_space_example(
        "two-trap-monotone",
        &["--print-state-valuations"],
        |assert| {
            assert
                .stdout(contains("ts1: a = 0, b = *, c = *\n"))
                .stdout(contains("ts2: a = 1, b = *, c = *\n"))
        },
    );
}
