"""Per-instance runner: GNU timeout + `time -p`, sequential or parallel."""

from __future__ import annotations

import argparse
import csv
import os
import re
import shlex
import subprocess
import sys
import time
from collections.abc import Callable, Sequence
from multiprocessing import Process
from pathlib import Path

RE_TIME = re.compile(r"\s*real\s*(\d+\.?\d*)\s*")
VALID_RESULTS = {"0", "1"}


def _result_line_offset() -> int:
    """Result line relative to `real`; override with OUTPUT_LINE."""
    if "OUTPUT_LINE" not in os.environ:
        return -1
    return int(os.environ["OUTPUT_LINE"])


def _spawn(command: str) -> None:
    print("Spawn:", command, flush=True)
    sys.exit(subprocess.run(command, shell=True, check=False).returncode)


def find_timeout_bin() -> str:
    for name in ("timeout", "gtimeout"):
        if os.system(f"{name} --help > /dev/null 2>&1") == 0:
            return name
    raise SystemExit("ERROR: No timeout utility found (need GNU timeout or gtimeout).")


def timeout_to_seconds(spec: str) -> int:
    spec = spec.strip()
    units = {"s": 1, "m": 60, "h": 3600, "d": 86400}
    if spec and spec[-1] in units:
        return int(float(spec[:-1]) * units[spec[-1]])
    return int(spec)


def _write_aggregation(path: Path, times: list[float], timeout_seconds: int | None) -> None:
    with path.open("w") as handle:
        handle.write("Time[s], No. Completed\n")
        if not times:
            return
        ordered = sorted(times)
        handle.write(f"{ordered[0]}, 0\n")
        for index, value in enumerate(ordered, start=1):
            handle.write(f"{value}, {index}\n")
        if timeout_seconds is not None:
            handle.write(f"{timeout_seconds}, {len(ordered)}\n")


def run_directory(
    timeout: str,
    bench_dir: Path,
    argv_for_input: Callable[[Path], Sequence[str]],
    out_dir: Path,
    parallel: int = 0,
    limit: int | None = None,
    timeout_bin: str | None = None,
    label: str | None = None,
) -> Path:
    """Run every `.aeon` input under timeout and time."""
    bench_dir = bench_dir.resolve()
    if not bench_dir.is_dir():
        raise SystemExit(f"Benchmark directory does not exist: {bench_dir}")

    timeout_bin = timeout_bin or find_timeout_bin()
    benchmarks = sorted(path.name for path in bench_dir.iterdir() if path.suffix == ".aeon")
    if limit is not None:
        benchmarks = benchmarks[:limit]
    if not benchmarks:
        raise SystemExit(f"No .aeon instances in {bench_dir}")

    out_dir = out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = label or out_dir.name
    times_path = out_dir / f"{stem}_times.csv"
    aggregation_path = out_dir / f"{stem}_aggregated.csv"

    print(">>>>>>>>>> START BENCHMARK RUN", flush=True)
    print("Timeout:", timeout, flush=True)
    print("Benchmark directory:", bench_dir, flush=True)
    print("Output directory:", out_dir, flush=True)
    print("Instances:", len(benchmarks), flush=True)
    print("Parallel:", parallel, flush=True)
    print("Timeout utility:", timeout_bin, flush=True)

    times_file = times_path.open("w", newline="")
    times_writer = csv.writer(times_file)
    times_writer.writerow(["Benchmark", "Time[s]", "Result"])
    aggregation_list: list[float] = []

    def process_result(process: Process, name: str, output_file: Path) -> None:
        print("Finished:", output_file, flush=True)
        is_success = process.exitcode == 0
        try:
            lines = output_file.read_text(errors="replace").splitlines()
        except OSError:
            lines = []
        # `time -p` ends the output with `real` / `user` / `sys`; a solver killed before printing
        # anything (e.g. without `-v`) leaves only these three lines.
        if len(lines) >= 3:
            time_line = lines[-3]
            result_index = -3 + _result_line_offset()
            if abs(result_index) > len(lines):
                result_index = -4
            result_line = lines[result_index] if len(lines) >= 4 else ""
            match = RE_TIME.match(time_line)
            if match:
                # `real` is present, so the process finished and time ran.
                # The result line is 0/1, or the error text when the exit code
                # is not a clean success. Only 0 and 1 count as completed.
                elapsed = match.group(1)
                outcome = result_line.strip()
                if is_success and outcome in VALID_RESULTS:
                    print("Success. Elapsed:", elapsed, flush=True)
                    aggregation_list.append(float(elapsed))
                else:
                    # A solver killed by a signal (e.g. 9 from the kernel when out of memory)
                    # exits with 128 + signal and cannot print why; its last line is kept.
                    if process.exitcode is not None and process.exitcode > 128:
                        killed = f"killed by signal {process.exitcode - 128}"
                        outcome = f"{killed} | last output line: {outcome}" if outcome else killed
                    print("Finished with error. Elapsed:", elapsed, flush=True)
                    print(outcome, flush=True)
                times_writer.writerow([name, elapsed, outcome])
            else:
                print("Fail. Last line of output:", flush=True)
                print(lines[-1], flush=True)
                times_writer.writerow([name, "FAIL", lines[-1]])
        elif lines:
            print("Fail. Last line of output:", flush=True)
            print(lines[-1], flush=True)
            times_writer.writerow([name, "FAIL", lines[-1]])
        else:
            print("Fail. No output found.", flush=True)
            times_writer.writerow([name, "FAIL", ""])
        times_file.flush()

    def start_one(bench: str) -> tuple[Process, str, Path]:
        name = Path(bench).stem
        input_file = bench_dir / bench
        output_file = out_dir / f"{name}_out.txt"
        inner = list(argv_for_input(input_file))
        if inner and inner[0].endswith(".py"):
            inner = [sys.executable, *inner]
        command = (
            f"{timeout_bin} {shlex.quote(timeout)} "
            f"{shlex.join(['time', '-p', *inner])} "
            f"> {shlex.quote(str(output_file))} 2>&1"
        )
        process = Process(target=_spawn, args=(command,))
        process.start()
        return process, name, output_file

    remaining = list(benchmarks)
    if parallel > 0:
        active: list[tuple[Process, str, Path]] = []
        while active or remaining:
            while len(active) < parallel and remaining:
                active.append(start_one(remaining.pop(0)))
            time.sleep(0.25)
            still_active: list[tuple[Process, str, Path]] = []
            for process, name, output_file in active:
                if process.is_alive():
                    still_active.append((process, name, output_file))
                else:
                    process_result(process, name, output_file)
            active = still_active
    else:
        for bench in remaining:
            print(">>>>>>>>>> START BENCHMARK", bench, "<<<<<<<<<<", flush=True)
            process, name, output_file = start_one(bench)
            process.join()
            process_result(process, name, output_file)

    _write_aggregation(aggregation_path, aggregation_list, timeout_to_seconds(timeout))
    times_file.close()
    print(">>>>>>>>>> FINISHED BENCHMARK RUN", out_dir, flush=True)
    return out_dir


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run a solver on every .aeon file in a directory."
    )
    parser.add_argument("timeout", help="GNU timeout duration, e.g. 10m")
    parser.add_argument("bench_dir", type=Path)
    parser.add_argument("script", help="Solver executable or Python script")
    parser.add_argument("-p", "--parallel", type=int, default=0)
    parser.add_argument("--out-dir", type=Path)
    parser.add_argument("--limit", type=int)
    args = parser.parse_args(argv)

    stamp = int(time.time())
    bench_tag = str(args.bench_dir).replace("/", "_").replace(".", "")
    out_dir = args.out_dir or Path(f"_run_{bench_tag}_{Path(args.script).name}_{stamp}")

    def argv_for_input(input_file: Path) -> list[str]:
        return [args.script, str(input_file)]

    run_directory(
        args.timeout,
        args.bench_dir,
        argv_for_input,
        out_dir,
        parallel=args.parallel,
        limit=args.limit,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
