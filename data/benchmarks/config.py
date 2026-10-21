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

# Default cargo bin when --binary is omitted. Pass --binary to compare any other build.
DEFAULT_BINARY_NAME = "inference_problem_solver"

ALL_STRATEGIES = (
    "instantiated-eager",
    "instantiated-lazy",
    "quantified-individual",
    "quantified-merge",
)


@dataclass(frozen=True)
class SolverRun:
    strategy: str

    @property
    def label(self) -> str:
        return self.strategy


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


def load_experiments() -> dict[str, Experiment]:
    with EXPERIMENTS_TOML.open("rb") as handle:
        raw = tomllib.load(handle)

    experiments: dict[str, Experiment] = {}
    for experiment_id, table in raw.get("experiments", {}).items():
        suites = []
        for suite_raw in table.get("suites", []):
            solvers = [
                SolverRun(strategy=entry["strategy"])
                for entry in suite_raw.get("solvers", [])
            ]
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


