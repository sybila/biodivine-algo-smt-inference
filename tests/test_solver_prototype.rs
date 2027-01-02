use assert_cmd::Command;
use predicates::prelude::*;
use predicates::str::{contains, ends_with};

// End-to-end tests for `solver_prototype`, copied from `test_inference_solver.rs`
// where the old exact and weighted binaries apply.

/// A `solver_prototype` invocation of the `infer` command.
fn infer_command() -> Command {
    let mut command = Command::cargo_bin("solver_prototype").unwrap();
    command.arg("infer");
    command
}

#[test]
fn run_inference_enumerate_states() {
    // If we only enumerate `s1`, we should get 8 solutions.
    infer_command()
        .arg("data/example_simple/three-state-cycle.aeon")
        .arg("--solutions=200")
        .arg("--print-state-valuations")
        .arg("--projection=s1/*")
        .assert()
        .success()
        .stdout(contains("Solution #8").and(contains("Solution #9").not()));

    // If we enumerate `s1` and `s2`, we should get 8*4=32 solutions.
    infer_command()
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
    infer_command()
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

    infer_command()
        .arg("data/toy_models/4v-activ-fully-spec.aeon")
        .arg("--soft-constraint-strategy=hard")
        .assert()
        .success()
        .stdout(ends_with("0\n"));
}

#[test]
fn run_inference_toy_model_4v_enforced() {
    // Same 4v model: `enforced` should SAT with penalty bounds `[1, 1]`.
    infer_command()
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
    infer_command()
        .arg("data/toy_models/4v-activ-fully-spec.aeon")
        .assert()
        .failure()
        .stderr(contains("FORBIDDEN"));

    infer_command()
        .arg("data/toy_models/4v-activ-fully-spec.aeon")
        .arg("--soft-constraint-strategy=forbidden")
        .assert()
        .failure()
        .stderr(contains("FORBIDDEN"));
}

#[test]
fn run_inference_perturbed_sat() {
    // Two perturbations force three distinct state valuations across two solutions.
    infer_command()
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
    infer_command()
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
        let mut command = infer_command();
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
    infer_command()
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
    infer_command()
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
    infer_command()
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
    infer_command()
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
    infer_command()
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
        infer_command()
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
        infer_command()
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
        infer_command()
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
    infer_command()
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
    infer_command()
        .arg(model)
        .arg("--soft-constraint-strategy=hard")
        .assert()
        .success()
        .stdout(ends_with("0\n"));

    // The default strategy (`forbidden`) rejects it.
    infer_command()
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
        let assert = infer_command()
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
        ("update-function-on-space-larger", "1\n"),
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

// Maximal trap space enumeration through the `maximal-trap-spaces` command.

/// A `solver_prototype` invocation of the `maximal-trap-spaces` command.
fn maximal_trap_spaces() -> Command {
    let mut command = Command::cargo_bin("solver_prototype").unwrap();
    command.arg("maximal-trap-spaces");
    command
}

const MAXIMAL_TRAP_SPACE_MODEL: &str = "data/example_trap_space/maximal-trap-spaces.aeon";
const MAXIMAL_TRAP_SPACE_RESULTS: [&str; 2] =
    ["space: a = 0, b = 0, c = *", "space: a = 1, b = 1, c = *"];

fn maximal_trap_space_lines(output: &[u8]) -> std::collections::BTreeSet<String> {
    String::from_utf8(output.to_vec())
        .unwrap()
        .lines()
        .map(str::to_string)
        .collect()
}

#[test]
fn cli_help_documents_global_and_command_options() {
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("--help")
        .assert()
        .success()
        .stdout(contains("Usage: solver_prototype [OPTIONS] <COMMAND>"))
        .stdout(
            contains("infer")
                .and(contains("maximal-trap-spaces"))
                .and(contains("minimal-trap-spaces")),
        )
        .stdout(
            contains("--solver")
                .and(contains("--propagate-observations"))
                .and(contains("--max-spec-expansion-arity")),
        );

    infer_command()
        .arg("--help")
        .assert()
        .success()
        .stdout(contains(
            "Usage: solver_prototype infer [OPTIONS] <MODEL_PATH>",
        ))
        .stdout(contains("--soft-constraint-strategy").and(contains("--solver")));

    maximal_trap_spaces()
        .arg("--help")
        .assert()
        .success()
        .stdout(contains(
            "Usage: solver_prototype maximal-trap-spaces [OPTIONS] --space <NAME> <MODEL_PATH>",
        ))
        .stdout(
            contains("--space <NAME>")
                .and(contains("--perturbation <PERTURBATION>"))
                .and(contains("--witness-expansion-cutoff"))
                .and(contains("--output-format <OUTPUT_FORMAT>"))
                .and(contains("--solver")),
        );

    minimal_trap_spaces()
        .arg("--help")
        .assert()
        .success()
        .stdout(contains(
            "Usage: solver_prototype minimal-trap-spaces [OPTIONS] --space <NAME> <MODEL_PATH>",
        ))
        .stdout(
            contains("--space <NAME>")
                .and(contains("--perturbation <PERTURBATION>"))
                .and(contains("--witness-expansion-cutoff"))
                .and(contains("--output-format <OUTPUT_FORMAT>"))
                .and(contains("--solver")),
        );
}

#[test]
fn maximal_trap_spaces_text_with_declared_space_and_encodings() {
    // The example model declares `M` with `proper_subspace` and `disjoint` position constraints.
    // Its maximal trap spaces are `000*` (the `c` component stays free) and `111*`.
    for solver in TRAP_SPACE_SOLVERS {
        let output = maximal_trap_spaces()
            .arg(MAXIMAL_TRAP_SPACE_MODEL)
            .args(["--space", "M"])
            .arg(format!("--solver={solver}"))
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let expected = MAXIMAL_TRAP_SPACE_RESULTS
            .iter()
            .map(|line| line.to_string())
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            maximal_trap_space_lines(&output.stdout),
            expected,
            "encoding `{solver}`"
        );
    }

    // Global options are also accepted before the command name.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("--solver=quantified-merge")
        .arg("maximal-trap-spaces")
        .arg(MAXIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "M"])
        .assert()
        .success()
        .stdout(contains("space: a = 0, b = 0, c = *\n"))
        .stdout(contains("space: a = 1, b = 1, c = *\n"));
}

#[test]
fn maximal_trap_spaces_json_output_and_solution_limit() {
    let output = maximal_trap_spaces()
        .arg(MAXIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "M", "--output-format", "json"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let results = json.as_array().expect("JSON output must be an array");
    assert_eq!(results.len(), 2);
    assert!(results.contains(&serde_json::json!({"a": "0", "b": "0", "c": "*"})));
    assert!(results.contains(&serde_json::json!({"a": "1", "b": "1", "c": "*"})));

    let output = maximal_trap_spaces()
        .arg(MAXIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "M", "--solutions=1"])
        .output()
        .unwrap();
    assert!(output.status.success());
    assert_eq!(
        maximal_trap_space_lines(&output.stdout).len(),
        1,
        "{:?}",
        String::from_utf8_lossy(&output.stdout)
    );

    // Zero is rejected by the positive count parser.
    maximal_trap_spaces()
        .arg(MAXIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "M", "--solutions=0"])
        .assert()
        .failure()
        .stderr(contains("the number of solutions must be at least 1"));
}

#[test]
fn maximal_trap_spaces_rejects_missing_or_undeclared_space_and_old_target_options() {
    // The candidate space is required.
    maximal_trap_spaces()
        .arg(MAXIMAL_TRAP_SPACE_MODEL)
        .assert()
        .failure()
        .stderr(contains("required arguments were not provided").and(contains("--space <NAME>")));

    // The name must refer to a space declared in the model.
    maximal_trap_spaces()
        .arg(MAXIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "missing"])
        .assert()
        .failure()
        .stderr(contains("does not declare space `missing`"));

    // The superseded target-based interface is gone.
    for option in ["--target", "--include-target"] {
        maximal_trap_spaces()
            .arg(MAXIMAL_TRAP_SPACE_MODEL)
            .args(["--space", "M"])
            .arg(option)
            .assert()
            .failure()
            .stderr(contains(format!("unexpected argument '{option}'")));
    }
}

#[test]
fn maximal_trap_spaces_rejects_unsupported_problems() {
    // Soft constraints are not supported.
    maximal_trap_spaces()
        .arg("data/example_trap_space/soft-constraint.aeon")
        .args(["--space", "M"])
        .assert()
        .failure()
        .stderr(contains("only supports hard constraints"));

    // Options that do not apply to this command are rejected by the CLI.
    maximal_trap_spaces()
        .arg(MAXIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "M", "--soft-constraint-strategy=hard"])
        .assert()
        .failure()
        .stderr(contains("unexpected argument '--soft-constraint-strategy'"));

    // Non-Boolean models are rejected by the space validation.
    maximal_trap_spaces()
        .arg("data/example_trap_space/non-boolean.aeon")
        .args(["--space", "M"])
        .assert()
        .failure()
        .stderr(contains("only supported in Boolean models"));

    // Inferred perturbation values are abstract and cannot be used as the context.
    maximal_trap_spaces()
        .arg("data/example_trap_space/perturbed-trap.aeon")
        .args(["--space", "ts_ko", "--perturbation", "inferred"])
        .assert()
        .failure()
        .stderr(
            contains("only supports concrete fixed perturbations")
                .and(contains("inferred"))
                .and(contains("issues/18")),
        );

    // A concrete fixed perturbation is evaluated as the context.
    maximal_trap_spaces()
        .arg("data/example_trap_space/perturbed-trap.aeon")
        .args(["--space", "ts_ko", "--perturbation", "ko"])
        .assert()
        .success()
        .stdout(contains("space: a = 0, b = *, c = *\n"));
}

// Minimal trap space enumeration through the `minimal-trap-spaces` command.

/// A `solver_prototype` invocation of the `minimal-trap-spaces` command.
fn minimal_trap_spaces() -> Command {
    let mut command = Command::cargo_bin("solver_prototype").unwrap();
    command.arg("minimal-trap-spaces");
    command
}

const MINIMAL_TRAP_SPACE_MODEL: &str = "data/example_trap_space/minimal-trap-spaces.aeon";
const MINIMAL_TRAP_SPACE_RESULTS: [&str; 2] =
    ["space: a = 1, b = 0, c = *", "space: a = 0, b = 1, c = *"];

#[test]
fn minimal_trap_spaces_text_with_declared_space_and_encodings() {
    // The example network has no fixed point (every update function flips its input), so
    // its minimal trap spaces are not single states: `10*` and `01*` are minimal because
    // fixing `c` destroys trapness.
    for solver in TRAP_SPACE_SOLVERS {
        let output = minimal_trap_spaces()
            .arg(MINIMAL_TRAP_SPACE_MODEL)
            .args(["--space", "M"])
            .arg(format!("--solver={solver}"))
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let expected = MINIMAL_TRAP_SPACE_RESULTS
            .iter()
            .map(|line| line.to_string())
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            maximal_trap_space_lines(&output.stdout),
            expected,
            "encoding `{solver}`"
        );
    }

    // Global options are also accepted before the command name.
    Command::cargo_bin("solver_prototype")
        .unwrap()
        .arg("--solver=quantified-merge")
        .arg("minimal-trap-spaces")
        .arg(MINIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "M"])
        .assert()
        .success()
        .stdout(contains("space: a = 1, b = 0, c = *\n"))
        .stdout(contains("space: a = 0, b = 1, c = *\n"));
}

#[test]
fn minimal_trap_spaces_json_output_and_solution_limit() {
    let output = minimal_trap_spaces()
        .arg(MINIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "M", "--output-format", "json"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let results = json.as_array().expect("JSON output must be an array");
    assert_eq!(results.len(), 2);
    assert!(results.contains(&serde_json::json!({"a": "1", "b": "0", "c": "*"})));
    assert!(results.contains(&serde_json::json!({"a": "0", "b": "1", "c": "*"})));

    let output = minimal_trap_spaces()
        .arg(MINIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "M", "--solutions=1"])
        .output()
        .unwrap();
    assert!(output.status.success());
    assert_eq!(
        maximal_trap_space_lines(&output.stdout).len(),
        1,
        "{:?}",
        String::from_utf8_lossy(&output.stdout)
    );

    minimal_trap_spaces()
        .arg(MINIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "M", "--solutions=0"])
        .assert()
        .failure()
        .stderr(contains("the number of solutions must be at least 1"));
}

#[test]
fn minimal_trap_spaces_rejects_missing_or_undeclared_space() {
    minimal_trap_spaces()
        .arg(MINIMAL_TRAP_SPACE_MODEL)
        .assert()
        .failure()
        .stderr(contains("required arguments were not provided").and(contains("--space <NAME>")));

    minimal_trap_spaces()
        .arg(MINIMAL_TRAP_SPACE_MODEL)
        .args(["--space", "missing"])
        .assert()
        .failure()
        .stderr(contains("does not declare space `missing`"));
}

#[test]
fn minimal_trap_spaces_rejects_unsupported_problems() {
    minimal_trap_spaces()
        .arg("data/example_trap_space/soft-constraint.aeon")
        .args(["--space", "M"])
        .assert()
        .failure()
        .stderr(contains("only supports hard constraints"));

    minimal_trap_spaces()
        .arg("data/example_trap_space/non-boolean.aeon")
        .args(["--space", "M"])
        .assert()
        .failure()
        .stderr(contains("only supported in Boolean models"));

    minimal_trap_spaces()
        .arg("data/example_trap_space/perturbed-trap.aeon")
        .args(["--space", "ts_ko", "--perturbation", "inferred"])
        .assert()
        .failure()
        .stderr(
            contains("only supports concrete fixed perturbations")
                .and(contains("inferred"))
                .and(contains("issues/18")),
        );
}
