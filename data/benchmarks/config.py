"""Shared paths and experiment-config loading for the in-repo benchmark harness."""

from __future__ import annotations

import tomllib
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent
# This directory is <crate>/data/benchmarks.
CRATE_ROOT = ROOT.parent.parent
EXPERIMENTS_TOML = ROOT / "experiments.toml"
CACHE_DIR = ROOT / ".cache"
RESULTS_DIR = ROOT / "results"

# Default cargo bin when --binary is omitted. Pass --binary to compare any other build (e.g. the
# deprecated `inference_problem_solver`, which takes the same `--solver` values but has no
# subcommands; pass `--solver-subcommand ""` for such a binary).
DEFAULT_BINARY_NAME = "solver_prototype"
# Subcommand of the default binary that runs fixed-point / trap-space inference.
DEFAULT_SOLVER_SUBCOMMAND = "solve"

ALL_STRATEGIES = (
    "instantiated-eager",
    "instantiated-lazy",
    "quantified-individual",
    "quantified-merge",
)


@dataclass(frozen=True)
class SolverRun:
    """One configured run of a suite: a `--solver` strategy, extra solver arguments, and the label
    that names its results (the strategy by default, so that variants of a strategy can differ)."""

    strategy: str
    label: str
    args: tuple[str, ...] = ()


@dataclass
class Suite:
    id: str
    name: str
    dir: Path
    url: str
    zip_name: str
    solvers: list[SolverRun] = field(default_factory=list)

    @property
    def zip_path(self) -> Path:
        return CACHE_DIR / self.zip_name


@dataclass
class Experiment:
    id: str
    description: str
    suites: list[Suite]


def _load_run(experiment_id: str, suite_id: str, entry: dict) -> SolverRun:
    """A `solvers` entry: `{ strategy = "...", label = "...", args = ["--option", "value"] }`, where
    `label` and `args` are optional."""
    strategy = entry["strategy"]
    if strategy not in ALL_STRATEGIES:
        raise SystemExit(f"{experiment_id}/{suite_id}: unknown strategy {strategy!r}")
    args = entry.get("args", [])
    if not isinstance(args, list) or not all(isinstance(arg, str) for arg in args):
        raise SystemExit(f"{experiment_id}/{suite_id}: `args` of {strategy!r} must be a list of strings")
    return SolverRun(strategy=strategy, label=entry.get("label", strategy), args=tuple(args))


def load_experiments() -> dict[str, Experiment]:
    with EXPERIMENTS_TOML.open("rb") as handle:
        raw = tomllib.load(handle)

    experiments: dict[str, Experiment] = {}
    for experiment_id, table in raw.get("experiments", {}).items():
        suites = []
        for suite_raw in table.get("suites", []):
            solvers = [_load_run(experiment_id, suite_raw["id"], entry) for entry in suite_raw.get("solvers", [])]
            labels = [run.label for run in solvers]
            duplicates = sorted({label for label in labels if labels.count(label) > 1})
            if duplicates:
                raise SystemExit(
                    f"{experiment_id}/{suite_raw['id']}: duplicate run label(s) {duplicates}; "
                    "give each variant of a strategy its own `label`."
                )
            suites.append(
                Suite(
                    id=suite_raw["id"],
                    name=suite_raw.get("name", suite_raw["id"]),
                    dir=ROOT / suite_raw["dir"],
                    url=suite_raw["url"],
                    zip_name=suite_raw["zip_name"],
                    solvers=solvers,
                )
            )
        experiments[experiment_id] = Experiment(
            id=experiment_id,
            description=table.get("description", ""),
            suites=suites,
        )
    return experiments


