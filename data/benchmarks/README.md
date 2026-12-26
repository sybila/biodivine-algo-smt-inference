# SMT inference benchmarks

> Maximal trap space enumeration benchmarks use a separate internal harness in
> [`maximal-trap-spaces/README.md`](./maximal-trap-spaces/README.md); they are not run in CI and
> are not part of the experiment families below.

Harness for comparing releases and variants of the SMT-based Boolean-network inference solver. It fetches instance zips from Seafile, unpacks them here, runs selected SMT strategies under GNU `timeout` + `time -p`, and writes per-instance logs plus timing CSVs.

Instances are not stored in git. `--experiment` selects a family from `experiments.toml`; a new family needs a table there plus a subdirectory.

## Requirements

- Python 3.11+ (stdlib only), `wget` or `curl`, and `unzip`
- GNU `timeout` (macOS: `gtimeout` from coreutils) and `/usr/bin/time` (`time -p`)
- A solver executable, either:
  - built from this crate (default cargo bin is `DEFAULT_BINARY_NAME` in `config.py`, `solver_prototype`; runs use its `solve` subcommand by default), or
  - any other build, passed with `--binary` (for a binary without subcommands, also pass `--solver-subcommand ""`)

No extra Python packages.

## Layout

| Path | Role |
|------|------|
| `run_benchmarks.py` | Main CLI: prepare + build + run |
| `check_environment.sh` | Check prerequisites without building or downloading |
| `prepare.py` | Internal download / unpack used by `run_benchmarks.py` |
| `experiments.toml` | Seafile URLs, instance dirs, default strategies |
| `run.py` | Per-instance runner |
| `collect_stats.py` | Solver statistics per Z3 check and per instance from the logs of `-v` runs - depends on logging specific, may not be compatible with past versions |
| `summarize_stats.py` | Summary of those statistics over the whole set of a run |
| `<experiment>/` | Unpacked `.aeon` instances (gitignored): `fixed-points/`, `trap-spaces/` |
| `.cache/` | Downloaded zips (gitignored) |
| `results/` | `_run_*` output (gitignored) |

## Commands

### 1) Check the environment

Check prerequisites:

```bash
cd data/benchmarks
./check_environment.sh
```

Checks Python, download and unzip tools, timeout, time, Cargo (a warning only, since `--binary` needs none), and crate layout. No build or download.

### 2) Fetch and run benchmarks

From the **crate root**:

```bash
python3 data/benchmarks/run_benchmarks.py --experiment fixed-points
python3 data/benchmarks/run_benchmarks.py --experiment fixed-points --prepare-only
python3 data/benchmarks/run_benchmarks.py --experiment fixed-points --solver instantiated-eager
python3 data/benchmarks/run_benchmarks.py --experiment trap-spaces --suite bbm-limited --suite omnipath -v
```

Or from `data/benchmarks/`:

```bash
python3 run_benchmarks.py --experiment fixed-points --suite omnipath --solver instantiated-eager --limit 2 --timeout 30s
```

Useful flags:

| Flag | Meaning |
|------|---------|
| `--experiment NAME` | Experiment family from `experiments.toml` (`fixed-points` or `trap-spaces`) |
| `--suite ID` | Repeatable suite id from that family |
| `--solver NAME` | Repeatable SMT strategy: every configured run of it (a plain run if the suite has none); by default all configured runs |
| `--run LABEL` | Repeatable configured run, by its label (see *Run variants* below) |
| `--solver-args="..."` | Extra solver arguments for every run, after the configured ones, as one shell-quoted string; use `=`, since the value starts with `--` |
| `--timeout 10m` | GNU timeout string |
| `-p N` | Parallel jobs (default `min(16, nproc)`; `0` = sequential). Mind the memory: mainly under the quantified encodings, larger instances can take several GB |
| `--limit N` | First N instances per suite (smoke runs) |
| `--binary PATH` | Solver executable to run (any release or variant) |
| `--solver-subcommand NAME` | Subcommand passed to the solver before the input file (default: `solve`; pass an empty string for binaries without subcommands, e.g. the deprecated `inference_problem_solver`) |
| `--prepare-only` | Download/unpack instances, then exit (do not run the solver) |
| `-v` / `--verbose` | Pass `--verbose` to the solver, and collect and summarize its statistics from logs (see *Statistics*) |

### Run variants

Each suite lists its runs in `experiments.toml`. A run is a `--solver` strategy, with optional solver `args` and a `label` (the strategy by default) that names its results, so one suite can run variants of a strategy:

```toml
solvers = [
    { strategy = "instantiated-lazy" },
    { strategy = "instantiated-lazy", label = "lazy-no-defer", args = ["--defer-lazy-consistency-lemmas", "false"] },
]
```

Labels must be unique within a suite, and the arguments must not make the solver print anything after its result line (see *Output*). Arguments are passed after the input file, so both solver-specific options and the global options of `solve` are accepted in the same way. For a one-off comparison without editing the file, use `--solver-args`, e.g. `--solver-args="--propagate-observations false"`; the batch's `run_info.txt` records it.

## Experiment: `fixed-points`

SAT 2026 Boolean suites. Integer BMA instances are not included for now.

| Suite | Instances | Strategies |
|-------|-----------|------------|
| `bbm` | Boolean BBM random-128 SAT-spec (~8k, large unzip) | eager, lazy, quantified-individual, quantified-merge |
| `omnipath` | Neural-diff sampled SCC (~144) | same four |

BBM unpacks to roughly 10 GB. Default timeout: 10 minutes.

## Experiment: `trap-spaces`

AAAI 2027 Boolean trap-space suites (legacy JSON `trap` annotations). In all of them, a trap-space value that the specification does not fix can be any of `0`, `1`, `*`. Details in `trap-spaces/README.md`.

| Suite | Instances | Strategies |
|-------|-----------|------------|
| `bbm` | BBM random-16 trap-spec (large, ~1.5 GB zip) | eager, lazy, quantified-individual, quantified-merge |
| `bbm-limited` | A subset of `bbm` (424) | same four |
| `omnipath` | Neural-diff sampled SCC with trap spaces (144) | same four |

Use `--suite` to skip the large `bbm` download, e.g. `--experiment trap-spaces --suite bbm-limited --suite omnipath`.

## Output

Each CLI invocation writes `results/_run_<experiment>_<unix>/`, with `run_info.txt` (the command, binary, the crate's git revision, solver subcommand, timeout, `--solver-args`, and the solver arguments of every selected run) and one directory per run, `<suite>_<label>_parallel/` (or `<suite>_<label>/` with `-p 0`):

- `<instance>_out.txt` — solver stdout/stderr plus `time -p`
- `<suite>_<label>_times.csv` — `Benchmark, Time[s], Result`; a timeout has `FAIL` as its time and the last log line as its result
- `<suite>_<label>_aggregated.csv` — cumulative completed-count curve
- with `-v`, the statistics files below

Expected output ends with a result line, then `real` / `user` / `sys`. When `real` is present the CSV stores that time and the result line: `0` / `1`, or the **error** text if the run finished with something else. Only `0` and `1` count as successfully finished (meaning this can't currently be used for computations enumerating more than one solution). A solver killed by a signal (e.g. by the kernel when out of memory) cannot print why, so its result is `killed by signal N`, followed by ` | last output line: ...` if it printed any. If `real` is missing, the time cell is `FAIL` and the result cell is the last log line. Set `OUTPUT_LINE` to select another line relative to `real` (default `-1`).

The runner does not handle Ctrl+C cleanly; leftover solver processes may need to be killed by hand.

### Statistics

With `-v`, the solver logs at level `info`, and the harness parses these logs (`collect_stats.py`, then `summarize_stats.py`; run them by hand to redo an existing batch: `python3 collect_stats.py results/_run_...`, then `python3 summarize_stats.py [--finished-only] results/_run_...`):

| File | Rows |
|------|------|
| `<instance>_check_stats.csv` | One per Z3 check of the main solver: its result and time, and the counts of its round (the pre-checks before it, the post-checks after it). A run cut off by the timeout can end with a check without a result. |
| `<instance>_overview_stats.csv` | One: the instance's times row, its number of Z3 checks and total Z3 time, the round counts summed, and the counts logged once per run (propagated and biased atoms). |
| `<suite>_<label>_summary_stats.csv` | One per quantity over the whole set, as `count, sum, mean, median, min, max`: the result counts (`sat`, `unsat`, `timeout`, `failed`), the wall time of finished instances, every overview column, and the time of every single Z3 check (`--finished-only`: statistics of finished instances only). |

The round counts: pre-/post-check rounds and their assertions, monotonicity lemmas, trap-space specification and consistency lemmas (and the assertions of the latter), quantified formulas, bounded-int bounds, and CEGAR counterexamples. Sidecar queries and CEGAR's counterexample searches do not log their Z3 checks, so they are not included.

- The statistics are parsed from the wording and the order of the solver's log messages, so they are specific to its version: a changed message leaves its column at zero (check the patterns in `collect_stats.py` after solver updates).
- They say most about `instantiated-lazy` (one check per refinement round) and `instantiated-eager` (lemmas generated up front); under the quantified encodings, most work happens inside Z3, so mostly only the quantified-formula counts and the Z3 times are filled.
- The `-v` logs are larger (about 0.3 MB per omnipath instance).
