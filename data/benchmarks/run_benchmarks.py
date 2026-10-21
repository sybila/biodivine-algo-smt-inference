#!/usr/bin/env python3
"""Prepare instances, resolve the solver binary, and run configured SMT strategies."""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import time
from pathlib import Path

from config import (
    ALL_STRATEGIES,
    CRATE_ROOT,
    DEFAULT_BINARY_NAME,
    RESULTS_DIR,
    SolverRun,
    Suite,
    load_experiments,
)
from prepare import count_aeon, prepare_experiment
from run import find_timeout_bin, run_directory


def default_parallel() -> int:
    return max(1, min(16, os.cpu_count() or 1))


def resolve_solvers(suite: Suite, requested: list[str] | None) -> list[SolverRun]:
    by_name = {item.strategy: item for item in suite.solvers}
    if not requested:
        return list(suite.solvers)

    resolved: list[SolverRun] = []
    for name in requested:
        if name in by_name:
            resolved.append(by_name[name])
        else:
            resolved.append(SolverRun(strategy=name))
    return resolved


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
        choices=ALL_STRATEGIES,
        help="Solver strategy (repeatable). Default: strategies listed for each suite.",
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
    parser.add_argument("-v", "--verbose", action="store_true", help="Pass --verbose to the solver")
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
    completed_dirs: list[Path] = []

    for suite in suites:
        solvers = resolve_solvers(suite, args.solvers)
        print(f"\n=== {suite.name} ({suite.id}, {count_aeon(suite.dir)} instances) ===")
        for solver in solvers:
            label = f"{suite.id}_{solver.label}"
            suffix = "_parallel" if parallel > 0 else ""
            out_dir = batch_dir / f"{label}{suffix}"
            print(f"\n--- {label} ---")

            def argv_for_input(input_file: Path, _solver: SolverRun = solver) -> list[str]:
                command = [str(binary), str(input_file), "--solver", _solver.strategy]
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

    print("\n========== SUMMARY ==========")
    print(f"Binary: {binary}")
    print(f"Results: {batch_dir}")
    for path in completed_dirs:
        times = next(path.glob("*_times.csv"), None)
        print(f"  {path.relative_to(batch_dir)}" + (f"  ({times.name})" if times else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
