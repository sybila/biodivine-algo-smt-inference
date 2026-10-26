# SMT inference benchmarks

Harness for comparing releases and variants of the SMT-based Boolean-network inference solver. It fetches instance zips from Seafile, unpacks them here, runs selected SMT strategies under GNU `timeout` + `time -p`, and writes per-instance logs plus timing CSVs.

Instances are not stored in git. `--experiment` selects a family from `experiments.toml`; a new family needs a table there plus a subdirectory.

## Requirements

- Python 3.11+ (stdlib only), `wget` or `curl`, and `unzip`
- GNU `timeout` (macOS: `gtimeout` from coreutils) and `/usr/bin/time` (`time -p`)
- A solver executable, either:
  - built from this crate (default cargo bin is `DEFAULT_BINARY_NAME` in `config.py`), or
  - any other build, passed with `--binary`

No extra Python packages.

## Layout

| Path | Role |
|------|------|
| `run_benchmarks.py` | Main CLI: prepare + build + run |
| `check_environment.sh` | Check prerequisites without building or downloading |
| `prepare.py` | Internal download / unpack used by `run_benchmarks.py` |
| `experiments.toml` | Seafile URLs, instance dirs, default strategies |
| `run.py` | Per-instance runner |
| `<experiment>/` | Unpacked `.aeon` instances (gitignored); currently just `fixed-points/` |
| `.cache/` | Downloaded zips (gitignored) |
| `results/` | `_run_*` output (gitignored) |

## Commands

### 1) Check the environment

Check prerequisites:

```bash
cd data/benchmarks
./check_environment.sh
```

Checks Python, timeout, time, Cargo, and crate layout. No build or download.

### Fetch and run benchmarks

From the **crate root**:

```bash
python3 data/benchmarks/run_benchmarks.py --experiment fixed-points
python3 data/benchmarks/run_benchmarks.py --experiment fixed-points --prepare-only
python3 data/benchmarks/run_benchmarks.py --experiment fixed-points --solver instantiated-eager
```

Or from `data/benchmarks/`:

```bash
python3 run_benchmarks.py --experiment fixed-points --suite omnipath --solver instantiated-eager --limit 2 --timeout 30s
```

Useful flags:

| Flag | Meaning |
|------|---------|
| `--experiment NAME` | Experiment family from `experiments.toml` (currently `fixed-points`) |
| `--suite ID` | Repeatable suite id from that family |
| `--solver NAME` | Repeatable SMT strategy; by default each suite uses its configured strategies |
| `--timeout 10m` | GNU timeout string |
| `-p N` | Parallel jobs (default `min(16, nproc)`; `0` = sequential) |
| `--limit N` | First N instances per suite (smoke runs) |
| `--binary PATH` | Solver executable to run (any release or variant) |
| `--prepare-only` | Download/unpack instances, then exit (do not run the 
solver) |
| `-v` / `--verbose` | Pass `--verbose` to the solver (extra log lines in the 
per-instance output) |

## Current experiment: `fixed-points`

SAT 2026 Boolean suites. Integer BMA instances are not included for now.

| Suite | Instances | Strategies |
|-------|-----------|------------|
| `bbm` | Boolean BBM random-128 SAT-spec (~8k, large unzip) | eager, lazy, quantified-individual, quantified-merge |
| `omnipath` | Neural-diff sampled SCC (~144) | same four |

BBM unpacks to roughly 10 GB. Default timeout: 10 minutes.

## Output

Each CLI invocation writes `results/_run_<experiment>_<unix>/<suite>_<strategy>/`:

- `<instance>_out.txt` — solver stdout/stderr plus `time -p`
- `<suite>_<strategy>_times.csv` — `Benchmark, Time[s], Result` or `Benchmark, FAIL` for timeouts
- `<suite>_<strategy>_aggregated.csv` — cumulative completed-count curve

Expected output ends with a result line, then `real` / `user` / `sys`. When `real` is present the CSV stores that time and the result line: `0` / `1`, or the **error** text if the run finished with something else. Only `0` and `1` count as successfuly finished (meaning this cant currently be used for computations enumerating more than one solution). If `real` is missing, the time cell is `FAIL` and the result cell is the last log line. Set `OUTPUT_LINE` to select another line relative to `real` (default `-1`).

The runner does not handle Ctrl+C cleanly; leftover solver processes may need to be killed by hand.
