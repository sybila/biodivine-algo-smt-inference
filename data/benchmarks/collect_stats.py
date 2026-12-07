#!/usr/bin/env python3
"""Collect solver statistics from the per-instance logs of benchmark runs made with `-v` (the
solver logs them at level `info`).

For every instance of every run directory (one with a `<label>_times.csv`), this writes next to
its `<instance>_out.txt`:

- `<instance>_check_stats.csv`: one row per Z3 check of the main solver, with its result and time
  and the counts of its round (the pre-checks before it and the post-checks after it). A run cut
  off by the timeout can end with a check without a result.
- `<instance>_overview_stats.csv`: one row, the instance's times-CSV row, its number of Z3 checks
  and total Z3 time, the round counts summed, and the counts logged once per run.

Usage: collect_stats.py RESULTS_DIR [RESULTS_DIR ...]  (a batch `results/_run_...` or one run
directory in it)

Caveats: the counts are parsed from the wording and the order of the solver's log messages
(`STATISTICS` below), so they are specific to the solver version (a changed message leaves its
column at zero). They say most about `instantiated-lazy` and `instantiated-eager`; under the
quantified encodings, most work happens inside Z3.
"""

from __future__ import annotations

import csv
import re
import sys
from pathlib import Path

# One log line, without the `[timestamp LEVEL module]` prefix.
LOG_PREFIX = re.compile(r"^\[[^\]]*\]\s*")
Z3_CALL = re.compile(r"^Calling the Z3 solver")
# Z3 times are printed as Rust durations (`Duration`'s `Debug`), e.g. `12.3ms`, `850µs`, `2.1s`.
Z3_RETURN = re.compile(r"^Z3 returned `([A-Z]+)` in (\S+?)[.:]?(\s|$)")
DURATION = re.compile(r"([0-9.]+)(ns|µs|us|ms|s)")
DURATION_UNITS = {"ns": 1e-9, "µs": 1e-6, "us": 1e-6, "ms": 1e-3, "s": 1.0}

# Where a message is logged, which decides the check its number belongs to:
PRE = "pre"  # in a pre-check: the next Z3 check
POST = "post"  # in a post-check: the last Z3 check
GLOBAL = "global"  # once per run, before solving: only in the per-instance sums

# Statistic name -> (phase, pattern) pairs whose first group is added to it. A pattern without a
# group counts its lines. Lazy extensions report "the model violates N ..." in post-checks, eager
# ones "N ... generated" in pre-checks; both are the lemmas of one kind, so they share a column.
STATISTICS: dict[str, list[tuple[str, re.Pattern[str]]]] = {
    "pre_check_rounds": [(PRE, re.compile(r"^Pre-check of `[^`]*` introduced"))],
    "pre_check_assertions": [(PRE, re.compile(r"^Pre-check of `[^`]*` introduced (\d+)"))],
    "post_check_rounds": [(POST, re.compile(r"^Post-check of `[^`]*` introduced"))],
    "post_check_assertions": [(POST, re.compile(r"^Post-check of `[^`]*` introduced (\d+)"))],
    "monotonicity_lemmas": [
        (PRE, re.compile(r"^Monotonicity: (\d+) lemma\(s\) generated")),
        (POST, re.compile(r"^Monotonicity: the model violates (\d+) lemma\(s\)")),
    ],
    "monotonicity_quantified": [(PRE, re.compile(r"^Monotonicity: (\d+) quantified formula"))],
    "ts_specification_lemmas": [
        (PRE, re.compile(r"^Trap spaces: (\d+) specification lemma\(s\) generated")),
        (POST, re.compile(r"^Trap spaces: the model violates (\d+) specification lemma")),
    ],
    "ts_consistency_lemmas": [
        (PRE, re.compile(r"^Trap spaces: (\d+) consistency lemma\(s\) generated")),
        (POST, re.compile(r"^Trap spaces: the model violates (\d+) consistency lemma")),
    ],
    "ts_consistency_assertions": [
        (PRE, re.compile(r"^Trap spaces: \d+ consistency lemma\(s\) generated, as (\d+) assertion")),
        (POST, re.compile(r"^Trap spaces: the model violates \d+ consistency lemma\(s\), as (\d+)")),
    ],
    "ts_quantified_specifications": [(PRE, re.compile(r"^Trap spaces: (\d+) quantified specification"))],
    "bounded_int_bounds": [(PRE, re.compile(r"^Bounded ints: (\d+) domain bound"))],
    "cegar_counterexamples": [(POST, re.compile(r"^CEGAR: round \d+, `[^`]*` has (\d+) new"))],
    "ts_biased_atoms": [(GLOBAL, re.compile(r"^Trap spaces: (\d+) space bound atom"))],
    "propagated_values": [(GLOBAL, re.compile(r"^Propagated (\d+) value"))],
    "propagated_equivalences": [(GLOBAL, re.compile(r"^Propagated \d+ value\(s\) and (\d+) equivalence"))],
}
CHECK_STATISTICS = [name for name, patterns in STATISTICS.items() if patterns[0][0] != GLOBAL]
CHECK_COLUMNS = ["check", "z3_result", "z3_time_s", *CHECK_STATISTICS]
TOTAL_COLUMNS = ["z3_checks", "z3_time_s", *STATISTICS]


def parse_log(path: Path) -> tuple[dict[str, float], list[dict]]:
    """The per-instance sums and the per-check rows of one `<instance>_out.txt` (zeros and no
    rows if it has no log lines)."""
    totals = dict.fromkeys(TOTAL_COLUMNS, 0.0)
    checks: list[dict] = []
    started = returned = 0

    def check(index: int) -> dict:
        while len(checks) < index:
            checks.append({"check": len(checks) + 1, "z3_result": "", "z3_time_s": 0.0, **dict.fromkeys(CHECK_STATISTICS, 0.0)})
        return checks[index - 1]

    for raw in path.read_text(errors="replace").splitlines():
        if not raw.startswith("["):
            continue
        line = LOG_PREFIX.sub("", raw)
        if Z3_CALL.match(line):
            started += 1
            totals["z3_checks"] += 1
            check(started)
            continue
        if match := Z3_RETURN.match(line):
            returned += 1
            row = check(returned)
            row["z3_result"] = match.group(1)
            if duration := DURATION.fullmatch(match.group(2)):
                seconds = float(duration.group(1)) * DURATION_UNITS[duration.group(2)]
                row["z3_time_s"] = seconds
                totals["z3_time_s"] += seconds
            continue
        for name, patterns in STATISTICS.items():
            for phase, pattern in patterns:
                if match := pattern.match(line):
                    value = float(match.group(1)) if pattern.groups else 1.0
                    totals[name] += value
                    if phase == PRE:
                        check(started + 1)[name] += value
                    elif phase == POST:
                        check(max(returned, 1))[name] += value
    return totals, checks


def format_cell(name: str, value) -> str:
    if name == "z3_time_s":
        return f"{value:.9f}"
    return str(int(value)) if isinstance(value, float) else str(value)


def write_csv(path: Path, header: list[str], rows: list[list[str]]) -> None:
    with path.open("w", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(header)
        writer.writerows(rows)


def run_directories(results_dir: Path) -> list[Path]:
    """`results_dir` if it is a run directory (it has a `<label>_times.csv`), else the run
    directories in it (a batch)."""
    if any(results_dir.glob("*_times.csv")):
        return [results_dir]
    return sorted(path for path in results_dir.iterdir() if path.is_dir())


def read_times(run_dir: Path) -> tuple[str, list[str], list[list[str]]] | None:
    """The label, header, and rows of the times CSV of `run_dir` (None without one)."""
    times_path = next(run_dir.glob("*_times.csv"), None)
    if times_path is None:
        return None
    with times_path.open(newline="") as handle:
        rows = list(csv.reader(handle))
    if not rows:
        return None
    return times_path.name.removesuffix("_times.csv"), rows[0], rows[1:]


def collect_run(run_dir: Path) -> int:
    """Write the two statistics files of every instance of one run directory that has solver log
    lines; returns the number of such instances."""
    times = read_times(run_dir)
    if times is None:
        return 0
    _, header, rows = times
    collected = 0
    for row in rows:
        log = run_dir / f"{row[0]}_out.txt"
        if not log.is_file():
            continue
        totals, checks = parse_log(log)
        if not checks:
            continue
        collected += 1
        write_csv(
            run_dir / f"{row[0]}_check_stats.csv",
            CHECK_COLUMNS,
            [[format_cell(name, check[name]) for name in CHECK_COLUMNS] for check in checks],
        )
        write_csv(
            run_dir / f"{row[0]}_overview_stats.csv",
            [*header, *TOTAL_COLUMNS],
            [[*row, *(format_cell(name, totals[name]) for name in TOTAL_COLUMNS)]],
        )
    if not collected:
        print(f"warning: {run_dir.name}: no solver log lines; run the benchmarks with `-v`", file=sys.stderr)
    return collected


def collect(results_dir: Path) -> int:
    """Collect every run directory in `results_dir` (or `results_dir` itself); returns the number
    of instances with statistics."""
    collected = 0
    for run_dir in run_directories(results_dir):
        count = collect_run(run_dir)
        if count:
            print(f"Statistics: {run_dir} ({count} instance(s): <instance>_check_stats.csv, <instance>_overview_stats.csv)")
        collected += count
    return collected


def main(argv: list[str]) -> int:
    if not argv:
        print(__doc__, file=sys.stderr)
        return 2
    for arg in argv:
        path = Path(arg)
        if not path.is_dir():
            raise SystemExit(f"Not a directory: {path}")
        collect(path)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
