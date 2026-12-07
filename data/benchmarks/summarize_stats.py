#!/usr/bin/env python3
"""Summarize the per-instance statistics of `collect_stats.py` over the whole set of a run.

For every run directory, this writes `<label>_summary_stats.csv` next to its times CSV: one row
per quantity, with the columns `statistic, count, sum, mean, median, min, max`:

- the result counts `instances`, `sat` (`1`), `unsat` (`0`), `timeout` (`FAIL`), and `failed`
  (anything else: an error message, `killed by signal N`, ...); only `count` is filled;
- `time_s`: the wall time of the finished instances;
- every column of the overview files, over the instances that have one;
- `z3_check_time_s`: the time of every single Z3 check of those instances.

Usage: summarize_stats.py [--finished-only] RESULTS_DIR [RESULTS_DIR ...]

`--finished-only` summarizes the statistics of finished instances (`0` / `1`) only. Run
`collect_stats.py` first (the harness runs both after a `-v` run); its caveats apply.
"""

from __future__ import annotations

import argparse
import csv
import statistics
import sys
from pathlib import Path

from collect_stats import TOTAL_COLUMNS, read_times, run_directories

FINISHED = {"0", "1"}
SUMMARY_COLUMNS = ["statistic", "count", "sum", "mean", "median", "min", "max"]


def read_csv(path: Path) -> list[dict[str, str]]:
    with path.open(newline="") as handle:
        return list(csv.DictReader(handle))


def count_row(name: str, count: int) -> list[str]:
    return [name, str(count), "", "", "", "", ""]


def summary_row(name: str, values: list[float]) -> list[str]:
    if not values:
        return count_row(name, 0)
    cells = [sum(values), statistics.fmean(values), statistics.median(values), min(values), max(values)]
    return [name, str(len(values)), *(f"{value:.6g}" for value in cells)]


def summarize_run(run_dir: Path, finished_only: bool) -> Path | None:
    """Write `<label>_summary_stats.csv` for one run directory; returns its path (None without a
    times CSV)."""
    times = read_times(run_dir)
    if times is None:
        return None
    label, header, rows = times
    instances = [dict(zip(header, row)) for row in rows]
    finished = [instance for instance in instances if instance["Result"] in FINISHED]
    timeouts = sum(instance["Time[s]"] == "FAIL" for instance in instances)

    overviews: list[dict[str, str]] = []
    check_times: list[float] = []
    for instance in finished if finished_only else instances:
        overview_path = run_dir / f"{instance['Benchmark']}_overview_stats.csv"
        if overview_path.is_file():
            overviews.extend(read_csv(overview_path))
            checks = read_csv(run_dir / f"{instance['Benchmark']}_check_stats.csv")
            check_times.extend(float(check["z3_time_s"]) for check in checks if check["z3_result"])
    if not overviews:
        print(f"warning: {run_dir.name}: no `<instance>_overview_stats.csv`; run `collect_stats.py` (after `-v`)", file=sys.stderr)

    summary = [
        count_row("instances", len(instances)),
        count_row("sat", sum(instance["Result"] == "1" for instance in finished)),
        count_row("unsat", sum(instance["Result"] == "0" for instance in finished)),
        count_row("timeout", timeouts),
        count_row("failed", len(instances) - len(finished) - timeouts),
        summary_row("time_s", [float(instance["Time[s]"]) for instance in finished]),
        *(summary_row(name, [float(overview[name]) for overview in overviews]) for name in TOTAL_COLUMNS),
        summary_row("z3_check_time_s", check_times),
    ]
    summary_path = run_dir / f"{label}_summary_stats.csv"
    with summary_path.open("w", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(SUMMARY_COLUMNS)
        writer.writerows(summary)
    print(
        f"Summary: {summary_path} ({len(instances)} instances, {len(finished)} finished; "
        f"statistics of {len(overviews)})"
    )
    return summary_path


def summarize(results_dir: Path, finished_only: bool = False) -> list[Path]:
    """Summarize every run directory in `results_dir` (or `results_dir` itself)."""
    return [path for run_dir in run_directories(results_dir) if (path := summarize_run(run_dir, finished_only))]


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("results_dirs", nargs="+", type=Path, metavar="RESULTS_DIR")
    parser.add_argument("--finished-only", action="store_true", help="Statistics of finished instances only")
    args = parser.parse_args(argv)
    for path in args.results_dirs:
        if not path.is_dir():
            raise SystemExit(f"Not a directory: {path}")
        summarize(path, args.finished_only)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
