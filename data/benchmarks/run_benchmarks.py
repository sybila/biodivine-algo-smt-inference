#!/usr/bin/env python3
"""Prepare instances, resolve the solver binary, and run configured SMT strategies."""

from __future__ import annotations

import argparse
import os
import shlex
import subprocess
import sys
import time
from pathlib import Path

from config import (
    ALL_STRATEGIES,
    CRATE_ROOT,
    DEFAULT_BINARY_NAME,
    DEFAULT_SOLVER_SUBCOMMAND,
    RESULTS_DIR,
    SolverRun,
    Suite,
    load_experiments,
)
from collect_stats import collect
from prepare import count_aeon, prepare_experiment
from run import find_timeout_bin, run_directory
from summarize_stats import summarize


def default_parallel() -> int:
    return max(1, min(16, os.cpu_count() or 1))


def resolve_solvers(suite: Suite, strategies: list[str], labels: list[str]) -> list[SolverRun]:
    """The runs of `suite` selected by `--solver` (every configured run of the strategy, or a
    plain run if the suite has none) and `--run` (by label); all runs if neither is given."""
    if not strategies and not labels:
        return list(suite.solvers)

    resolved = [run for run in suite.solvers if run.strategy in strategies or run.label in labels]
    for strategy in strategies:
        if not any(run.strategy == strategy for run in suite.solvers):
            resolved.append(SolverRun(strategy=strategy, label=strategy))
    return resolved


def git_revision() -> str:
    """The crate's commit (with `-dirty` if there are uncommitted changes), for the run info."""
    try:
        completed = subprocess.run(
            ["git", "describe", "--always", "--dirty"], cwd=CRATE_ROOT, capture_output=True, text=True
        )
    except OSError:
        return "unknown"
    return completed.stdout.strip() or "unknown"


def build_solver(repo_root: Path) -> Path:
    binary = repo_root / "target" / "release" / DEFAULT_BINARY_NAME
    print(f"Building {DEFAULT_BINARY_NAME} in {repo_root}", flush=True)
    completed = subprocess.run(
        ["cargo", "build", "--release", "--bin", DEFAULT_BINARY_NAME],
        cwd=repo_root,
    )
    if completed.returncode != 0:
        raise SystemExit(f"cargo build failed with exit code {completed.returncode}")
    if not binary.is_file():
        raise SystemExit(f"cargo build succeeded but {binary} is missing")
    return binary


def resolve_binary(binary: Path | None) -> Path:
    if binary is not None:
        path = binary.expanduser().resolve()
        if not path.is_file():
            raise SystemExit(f"--binary not found: {path}")
        if not os.access(path, os.X_OK):
            raise SystemExit(f"--binary is not executable: {path}")
        return path

    if not (CRATE_ROOT / "Cargo.toml").is_file():
        raise SystemExit(
            f"No Cargo.toml at {CRATE_ROOT}. Pass --binary PATH to an existing solver."
        )
    return build_solver(CRATE_ROOT)


def parse_args(argv: list[str] | None) -> argparse.Namespace:
    experiments = load_experiments()
    parser = argparse.ArgumentParser(
        description="Fetch and run SMT inference benchmark experiments.",
    )
    parser.add_argument(
        "--experiment",
        default="fixed-points",
        choices=sorted(experiments),
        help="Experiment family from `experiments.toml` (default: fixed-points)",
    )
    parser.add_argument(
        "--suite",
        action="append",
        dest="suites",
        help="Repeatable suite id from the selected experiment family (default: all)",
    )
    parser.add_argument(
        "--solver",
        action="append",
        dest="solvers",
        default=[],
        choices=ALL_STRATEGIES,
        help="Solver strategy (repeatable): every configured run of it. Default: all configured runs.",
    )
    parser.add_argument(
        "--run",
        action="append",
        dest="runs",
        default=[],
        help="Configured run label from `experiments.toml` (repeatable).",
    )
    parser.add_argument(
        "--solver-args",
        default="",
        help="Extra solver arguments for every run, after the configured ones (one shell-quoted string).",
    )
    parser.add_argument("--timeout", default="10m", help="GNU timeout duration (default: 10m)")
    parser.add_argument(
        "-p",
        "--parallel",
        type=int,
        default=None,
        help=f"Max concurrent instances (default: {default_parallel()}; 0 = sequential)",
    )
    parser.add_argument("--limit", type=int, help="Run only the first N instances per suite")
    parser.add_argument("--prepare-only", action="store_true", help="Download/unpack, then exit")
    parser.add_argument("--binary", type=Path, help="Path to the solver executable")
    parser.add_argument(
        "--solver-subcommand",
        default=DEFAULT_SOLVER_SUBCOMMAND,
        help=(
            "Subcommand passed to the solver before the input file (default: `solve`). "
            "Pass an empty string for binaries without subcommands, e.g. the deprecated "
            "`inference_problem_solver`."
        ),
    )
    parser.add_argument(
        "-v",
        "--verbose",
        action="store_true",
        help="Pass --verbose to the solver, and collect and summarize its statistics (`collect_stats.py`, `summarize_stats.py`)",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)

    experiment = load_experiments()[args.experiment]
    suites = experiment.suites
    if args.suites:
        wanted = set(args.suites)
        suites = [suite for suite in experiment.suites if suite.id in wanted]
        missing = wanted - {suite.id for suite in suites}
        if missing:
            known = ", ".join(suite.id for suite in experiment.suites)
            raise SystemExit(f"Unknown suite(s) {sorted(missing)} for {args.experiment}. Known: {known}")
    known_labels = {run.label for suite in suites for run in suite.solvers}
    unknown_labels = sorted(set(args.runs) - known_labels)
    if unknown_labels:
        raise SystemExit(f"Unknown run label(s) {unknown_labels}. Known: {', '.join(sorted(known_labels))}")
    extra_args = shlex.split(args.solver_args)

    prepare_experiment(args.experiment, [suite.id for suite in suites])

    if args.prepare_only:
        print("Prepare finished.")
        return 0

    binary = resolve_binary(args.binary)
    print(f"Using binary: {binary}")
    timeout_bin = find_timeout_bin()
    parallel = default_parallel() if args.parallel is None else args.parallel
    stamp = int(time.time())
    batch_dir = RESULTS_DIR / f"_run_{args.experiment}_{stamp}"
    batch_dir.mkdir(parents=True, exist_ok=True)

    print(f"Results batch: {batch_dir}")
    # The selected runs with their solver arguments, as `experiments.toml` may change later.
    selected = [(suite, resolve_solvers(suite, args.solvers, args.runs)) for suite in suites]
    subcommand = [args.solver_subcommand] if args.solver_subcommand else []
    run_lines = [
        f"run {suite.id}_{run.label}: {shlex.join([*subcommand, '--solver', run.strategy, *run.args, *extra_args])}\n"
        for suite, runs in selected
        for run in runs
    ]
    (batch_dir / "run_info.txt").write_text(
        f"command: {shlex.join(sys.argv)}\n"
        f"binary: {binary}\n"
        f"crate revision: {git_revision()}\n"
        f"solver subcommand: {args.solver_subcommand or '(none)'}\n"
        f"timeout: {args.timeout}\n"
        f"parallel: {parallel}\n"
        f"solver args: {shlex.join(extra_args)}\n" + "".join(run_lines)
    )
    completed_dirs: list[Path] = []

    for suite, solvers in selected:
        print(f"\n=== {suite.name} ({suite.id}, {count_aeon(suite.dir)} instances) ===")
        for solver in solvers:
            label = f"{suite.id}_{solver.label}"
            suffix = "_parallel" if parallel > 0 else ""
            out_dir = batch_dir / f"{label}{suffix}"
            print(f"\n--- {label} ---")

            def argv_for_input(input_file: Path, _solver: SolverRun = solver) -> list[str]:
                command = [
                    str(binary),
                    *subcommand,
                    str(input_file),
                    "--solver",
                    _solver.strategy,
                ]
                command += [*_solver.args, *extra_args]
                if args.verbose:
                    command.append("--verbose")
                return command

            run_directory(
                args.timeout,
                suite.dir,
                argv_for_input,
                out_dir,
                parallel=parallel,
                limit=args.limit,
                timeout_bin=timeout_bin,
                label=label,
            )
            completed_dirs.append(out_dir)

    if args.verbose:
        print()
        collect(batch_dir)
        summarize(batch_dir)

    print("\n========== SUMMARY ==========")
    print(f"Binary: {binary}")
    print(f"Results: {batch_dir}")
    for path in completed_dirs:
        times = next(path.glob("*_times.csv"), None)
        print(f"  {path.relative_to(batch_dir)}" + (f"  ({times.name})" if times else ""))
    print(f"Run info: {batch_dir / 'run_info.txt'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
