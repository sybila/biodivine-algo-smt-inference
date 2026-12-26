# Maximal trap space benchmarks

Internal, manual benchmarks for maximal trap space enumeration
(`enumerate_maximal_trap_spaces` / `for_each_maximal_trap_space`). They are **not** run in CI:
CI keeps running the correctness tests only.

The committed results and analysis are in [`REPORT.md`](./REPORT.md).

Typical runtime after the release build: the quick profile finishes in a few seconds (the recorded
run had 30 tasks and under 1 s of solver wall time total). The full profile is bounded by the
per-case timeouts; the recorded run used 45 s / 3 GiB limits and 16 workers and finished in about
4 minutes (with 45 s timeouts, 45+ concrete large models timed out and 2 hit the 3 GiB memory
limit). The first BBM run also clones the BBM repository (several hundred MB).

## Running

From the repository root, one command builds and runs a profile:

```bash
# Small smoke profile: synthetic stress cases + the 8 smallest BBM models.
scripts/benchmark_maximal_trap_spaces.sh quick

# Comprehensive profile: all synthetic stress cases across encodings + all concrete BBM models
# and the unknown-function variants of small/medium BBM models (bounded by timeouts).
scripts/benchmark_maximal_trap_spaces.sh full
```

Requirements: bash, Rust/Cargo, Linux (`/proc` is used for peak memory and memory limits), and
`git` for fetching the Biodivine Boolean Models (BBM) dataset on the first `full`/BBM run.
`--synthetic-only` avoids the BBM clone entirely. To use an existing BBM checkout:

```bash
scripts/benchmark_maximal_trap_spaces.sh quick --bbm-dir /path/to/biodivine-boolean-models
```

Other options:

| Option | Meaning |
|--------|---------|
| `--bbm-dir PATH` | Use an existing BBM checkout (contains `models/`). Default: `.cache/biodivine-boolean-models`, cloned on first use. |
| `--synthetic-only` | Generate/run synthetic cases only (no BBM). |
| `--timeout SECONDS` | Per-case wall-clock timeout (default: 60 quick, 120 full). |
| `--memory-mb MiB` | Per-case resident-memory limit (default: 4096). The driver kills a child whose `VmRSS` exceeds it. |
| `--parallel N` | Concurrent isolated case processes (default: `min(nproc, 4)` quick, `min(nproc, 8)` full). |
| `--verbose` | Keep the solver INFO log of each case (`<task_id>.log`). Statistics are collected regardless. |

The script writes generated inputs to `cases/<profile>/` and results to
`results/<profile>_<UTC timestamp>/` (both gitignored). The binary itself also has `generate`,
`run` and `single` subcommands; for example a single case can be run directly:

```bash
cargo build --release --bin bench_maximal_trap_spaces
./target/release/bench_maximal_trap_spaces single \
    --model cases/quick/synthetic_uninterpreted_or_hub_2x3.aeon \
    --target 00****** --encoding instantiated-eager
```

`generate` writes a `cases.tsv` manifest (id, group, model, target, include-target, encodings,
description); `run` executes every manifest row in an isolated child process with the configured
timeout and memory limit.

## Cases

### Synthetic stress cases

All synthetic cases are generated deterministically by the binary.

- **OR-hub (concrete and uninterpreted).** Each of `G` independent groups has a hub `h_g` with
  `f(h_g) = AND(y_{g,1}, ..., y_{g,M})` and `M` self-regulating choices `y_{g,j}` with
  `f(y_{g,j}) = y_{g,j}`. The target fixes all hubs to `0` and leaves the choices `*`. A network
  has `M^G` maximal trap spaces (one choice fixed to `0` per group, all others `*`), all at level
  `G`; earlier levels are UNSAT and later levels are UNSAT after the blockers. The *concrete*
  variant has fully specified functions; the *uninterpreted* variant removes all `$` update
  functions and adds two fixed-point annotations (all-zero and all-one), so enumeration ranges
  over all monotone networks with this topology and those fixed points. The union over all valid
  networks is much larger than `M^G` and exercises the conditional blocker `¬TrapSpace(X)`.
- **Identity levels.** `n` independent self-loops `f(x_i) = x_i`, universal target with
  `include_target = false`. There are `2n` maximal proper trap spaces (all at level 1) and `n`
  level iterations; levels `2..n` are UNSAT.

| Profile | Synthetic case | `G x M` / `n` | Encodings |
|---------|----------------|---------------|-----------|
| quick | concrete OR-hub `2x3` | 8 vars, 9 spaces | eager, lazy |
| quick | concrete OR-hub `3x3` | 12 vars, 27 spaces | eager |
| quick | uninterpreted OR-hub `2x3` | 8 vars, 49 union spaces | eager, lazy |
| quick | identity levels `n=30` | 30 vars | eager, lazy |
| full | concrete OR-hub `2x3`, `3x3` | 8/12 vars | all four |
| full | concrete OR-hub `3x4`, `4x4` | 15/20 vars, 64/256 spaces | eager, lazy |
| full | uninterpreted OR-hub `2x3` | 8 vars | all four |
| full | uninterpreted OR-hub `3x3`, `2x6`, `3x4` | 12/14/15 vars | eager, lazy |
| full | identity levels `n=30`, `n=50` | 30/50 vars | eager, lazy |

`eager/lazy` are `instantiated-eager` / `instantiated-lazy`; “all four” additionally includes
`quantified-individual` and `quantified-merge`.

### Real-world BBM cases

The runner consumes the [Biodivine Boolean Models](https://github.com/sybila/biodivine-boolean-models)
repository (lazily cloned into `.cache/` or passed with `--bbm-dir`).

- **Concrete (`bbm-concrete`).** The model's `model.aeon` is used as-is (variables with a `$`
  update function are fully specified; variables without one remain uninterpreted, typically free
  source/input variables). The target is universal and `include_target = false`, so the result is
  the set of maximal **proper** trap spaces of the model.
- **Unknown functions with fixed points (`bbm-unknown-fixed-points`).** All `$` update-function
  lines are removed, keeping the regulatory graph (including its monotonicity/essentiality
  constraints). Up to five fixed points of the original concrete model are found with Z3 (free
  input/source variables are left unconstrained) and appended as `state : fixed_point`
  annotations; this is done for models with at most 15 variables, and can be extended to larger
  models without switching away from a solver. Enumeration then ranges over all valid networks
  with that topology and those fixed points. This stresses the witness applications of
  `¬TrapSpace(X)` because every update function is now uninterpreted and receives instantiated
  lemmas.

`quick` takes the 8 smallest BBM models (concrete: eager + lazy; unknown: eager for models with
<= 10 variables). `full` takes all concrete BBM models (eager; plus lazy for <= 15 variables) and
the unknown-function variant of all models with <= 15 variables that have a fixed point (eager;
plus lazy for <= 10 variables).

## What is measured

Every child process runs one case and reports:

- **Wall-clock time** of the enumeration call, and **peak resident memory** (`VmHWM` from
  `/proc/self/status`, plus driver-side polling used for the memory limit).
- **Per level** (`level` is the bound `k` on fixed target-free variables):
  - `checks`: calls to `Solver::check_with_assumptions` in the enumeration driver;
  - `z3_checks` / `z3_time_ms`: actual Z3 calls and time, counted from the solver INFO log;
  - `spaces`: spaces reported at that level;
  - `blockers`: blockers asserted at that level;
  - `blocker_variables`: sum of the number of variables in each asserted blocker;
  - `witness_applications`: function applications in the `¬TrapSpace(X)` part of the blockers
    (including concretely expanded input points, see below);
  - `witness_constants` / `any_witness_arguments`: fresh witness constants allocated / argument
    positions filled with them;
  - `formula_terms`: approximate leaf-term count of the blockers
    (`4 * variables + witness_applications` per blocker);
  - `elapsed_ms`: wall time of the level.
- **Added lemmas**, parsed from the solver's INFO log (same messages that
  `data/benchmarks/collect_stats.py` parses): instantiated monotonicity lemmas, trap-space
  specification lemmas, trap-space consistency lemmas/assertions, and quantified-formula counts.
  Like `collect_stats.py`, these counts depend on the log wording of the current solver version.

The driver writes per task:

- `<task_id>.json` — complete structured result including the per-level arrays;
- `<task_id>_levels.csv` — the per-level table;
- `<task_id>.log` — solver INFO log (empty unless `--verbose`);
- `results.csv` — one row per task with all totals;
- `summary.csv` — aggregation by case group and encoding;
- `run_info.txt` — command, counts, timeouts, memory limit and parallelism.

## Implementation note: witness expansion

`mk_not_trap_space_formula` has two exact encodings for an uninterpreted update function with a
fixed output in `X`:

- if the box has at most `WITNESS_EXPANSION_CUTOFF = 5` regulators marked `*`, enumerate all
  `2^k` concrete input points (applications to constants), so the same applications and lemmas are
  reused across blockers;
- otherwise use the compact fresh-witness constant encoding (one application per fixed variable,
  witnesses shared by argument position).

The cutoff keeps the formula small for high-arity functions while avoiding the quadratic
instantiated-lemma growth observed for fresh witness points on typical BBM-scale in-degrees.
Both paths are covered by the existing `¬TrapSpace(X)` oracle test (it checks the default formula
and explicitly calls the helper with cutoffs `0` and `2`).
