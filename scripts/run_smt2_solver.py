#!/usr/bin/env python3
"""Dump the SMT-LIB query of one inference problem and solve it with an external solver.

Runs `inference_problem_solver --dump-smt2` on the instance, then Z3 or cvc5 on the dump.
Prints `1` (sat), `0` (unsat), or `?` (unknown or timeout), like the binary, or `error` (the
dump or the external solver failed; the reason goes to stderr).
With `--verbose`, prints progress messages (prefixed `[run_smt2_solver]`), the external
solver's output as it comes, and a report: the commands, the result (sat, unsat, unknown,
timeout, error, or dump_error), the times, and the dump size.

Example (from the repository root):

    python3 scripts/run_smt2_solver.py --external cvc5 --strategy quantified-merge \\
        data/example_trap_space/two-trap-monotone.aeon -- --finite-model-find

Arguments after `--` go to the external solver. For cvc5, `--force-logic=ALL` is added
unless they set a logic (the dump has no `set-logic`). On satisfiable quantified queries,
cvc5 answers `unknown` unless given e.g. `--finite-model-find` or `--mbqi`.
"""

import argparse
import glob
import os
import shlex
import signal
import subprocess
import sys
import tempfile
import threading
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STRATEGIES = ["quantified-merge", "quantified-individual", "instantiated-eager"]
ANSWERS = ["sat", "unsat", "unknown"]


def default_z3():
    """The standalone Z3 downloaded by the `z3-gh-release` feature, else `z3` on PATH."""
    found = sorted(glob.glob(os.path.join(REPO, "target/*/build/z3-sys-*/out/z3-*/bin/z3")))
    return found[0] if found else "z3"


def default_cvc5():
    """The last `~/opt/cvc5-*/bin/cvc5` in name order, else `cvc5` on PATH."""
    found = sorted(glob.glob(os.path.expanduser("~/opt/cvc5-*/bin/cvc5")))
    return found[-1] if found else "cvc5"


def run(command, timeout=None, live=False):
    """Run `command`; return (stdout, stderr, seconds, return code or None on timeout).

    With `live`, its output is shown as it comes: stdout is forwarded (and still returned),
    stderr goes to our stderr directly (and "" is returned for it). A command that cannot
    be started returns the reason as stderr and the code -1.
    """
    start = time.monotonic()
    pipe = subprocess.PIPE
    try:
        process = subprocess.Popen(command, stdout=pipe, stderr=None if live else pipe,
                                   text=True)
    except OSError as error:
        return "", f"{error}\n", 0.0, -1
    with process:
        if live:
            lines = []

            def forward():
                for line in process.stdout:
                    sys.stdout.write(line)
                    sys.stdout.flush()
                    lines.append(line)

            reader = threading.Thread(target=forward)
            reader.start()
        try:
            if live:
                process.wait(timeout)
            else:
                stdout, stderr = process.communicate(timeout=timeout)
            code = process.returncode
        except subprocess.TimeoutExpired:
            process.kill()
            if live:
                process.wait()
            else:
                stdout, stderr = process.communicate()
            code = None
        seconds = time.monotonic() - start
        if live:
            reader.join()
            stdout, stderr = "".join(lines), ""
    return stdout, stderr, seconds, code


def human_size(size):
    for unit in ["B", "kB", "MB"]:
        if size < 1000:
            return f"{size} B" if unit == "B" else f"{size:.1f} {unit}"
        size /= 1000
    return f"{size:.1f} GB"


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("instance", help="path to the .aeon instance")
    parser.add_argument("--external", choices=["z3", "cvc5"], required=True)
    parser.add_argument("--strategy", choices=STRATEGIES, required=True,
                        help="the binary's --solver")
    # The binary's defaults.
    parser.add_argument("--boolean-quantifier-optimization", choices=["true", "false"],
                        default="true")
    parser.add_argument("--propagate-observations", choices=["true", "false"], default="true")
    parser.add_argument("--timeout", type=float, metavar="SECONDS",
                        help="time limit of the external solver (default: none)")
    parser.add_argument("--keep-dump", metavar="PATH", help="write the dump to PATH and keep it")
    parser.add_argument("-v", "--verbose", action="store_true",
                        help="print progress, the external solver's output, and a report")
    parser.add_argument("--binary", help="path to inference_problem_solver",
                        default=os.path.join(REPO, "target/release/inference_problem_solver"))
    parser.add_argument("--z3", default=default_z3(), help="path to z3")
    parser.add_argument("--cvc5", default=default_cvc5(), help="path to cvc5")
    parser.add_argument("external_options", nargs="*", help="options for the external solver")
    args = parser.parse_args()

    external = list(args.external_options)
    if args.external == "cvc5" and not any(o.startswith("--force-logic") for o in external):
        external.insert(0, "--force-logic=ALL")

    # A SIGTERM (e.g. from `timeout`) exits normally, so the temporary dump is removed.
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(128 + signal.SIGTERM))
    if args.keep_dump:
        dump = args.keep_dump
    else:
        handle, dump = tempfile.mkstemp(suffix=".smt2")
        os.close(handle)

    def progress(message):
        if args.verbose:
            print(f"[run_smt2_solver] {message}", flush=True)

    try:
        dump_command = [
            args.binary,
            "--solver", args.strategy,
            "--boolean-quantifier-optimization", args.boolean_quantifier_optimization,
            "--propagate-observations", args.propagate_observations,
            "--dump-smt2", dump,
            args.instance,
        ]
        progress("Running inference_problem_solver to dump the query...")
        _, stderr, dump_seconds, code = run(dump_command)
        dump_info = f"{dump_seconds:.2f} s"
        solve_command, solve_info = None, "-"

        if code != 0:
            sys.stderr.write(stderr)
            progress(f"inference_problem_solver failed after {dump_seconds:.2f} s.")
            result = "dump_error"
        else:
            dump_info += f", {human_size(os.path.getsize(dump))}"
            temporary = "" if args.keep_dump else ", temporary"
            progress(f"Query dumped at {dump} ({dump_info}{temporary}).")

            solver = args.z3 if args.external == "z3" else args.cvc5
            solve_command = [solver, *external, dump]
            progress(f"Running {args.external}; its output follows.")

            stdout, stderr, solve_seconds, code = run(solve_command, args.timeout, args.verbose)
            solve_info = f"{solve_seconds:.2f} s"
            ending = "timed out" if code is None else "finished"
            progress(f"{args.external} {ending} after {solve_info}.")

            # The answer is the first such line: statistics (e.g. Z3's `-st`) may follow it.
            lines = (line.strip() for line in stdout.splitlines())
            answer = next((line for line in lines if line in ANSWERS), None)
            result = "timeout" if code is None else answer or "error"
            if result == "error":
                # With `--verbose`, the output was already shown (stderr is only a start error).
                sys.stderr.write(stderr if args.verbose else stdout + stderr)

        if not args.verbose:
            print({"sat": "1", "unsat": "0", "unknown": "?", "timeout": "?"}.get(result, "error"))
            return

        report = [
            ("instance", args.instance),
            ("encoding strategy", f"{args.strategy} (boolean quantifier optimization: "
                                  f"{args.boolean_quantifier_optimization}, propagate "
                                  f"observations: {args.propagate_observations})"),
            ("external", shlex.join([args.external, *external])),
            ("dump cmd", shlex.join(dump_command)),
            ("solve cmd", shlex.join(solve_command) if solve_command else "-"),
            ("result", result),
            ("dump", dump_info),
            ("solve", solve_info),
        ]
        width = max(len(key) for key, _ in report) + 2
        print("\n--- [run_smt2_solver summary] ---")
        for key, value in report:
            print(f"{key + ':':<{width}}{value}")
    finally:
        if not args.keep_dump and os.path.exists(dump):
            os.remove(dump)


if __name__ == "__main__":
    main()
