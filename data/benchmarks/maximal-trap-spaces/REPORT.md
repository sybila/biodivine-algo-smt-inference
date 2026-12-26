# Maximal trap space enumeration: benchmark report

Internal benchmark record for issue
[#16](https://github.com/sybila/biodivine-algo-smt-inference/issues/16). The harness and case
definitions are documented in [`README.md`](./README.md). Benchmarks are manual and are not run
in CI.

## Summary

- **The main scalability bottleneck is the number of reported spaces and the per-space blocker
  checks**, which is output-bound: every reported space costs one SAT check plus one final UNSAT
  check per level, and every blocker stays in the incremental solver.
- **Concrete networks with fully specified update functions are cheap** (all 8 quick concrete BBM
  models and the concrete OR-hub up to 256 spaces run in milliseconds). Fully specified update
  functions are inlined as formulas without function symbols, so they generate no monotonicity
  lemmas. BBM concrete models still contain variables without an explicit `$` function (typically
  free source/input variables), so their blockers generate trap-space specification lemmas —
  roughly linear in the number of blockers (mean 17.7, max 150 in the recorded full run) — but
  still zero monotonicity lemmas.
- **Uninterpreted update functions with many `*` regulators expose the predicted witness
  bottleneck.** Each `¬TrapSpace(X)` disjunct used a fresh witness constant, so every blocker
  introduced new function applications. With the eager instantiated encoding, monotonicity
  lemmas grow quadratically in the number of witness applications: the `3x3` uninterpreted OR-hub
  generated **272,724** monotonicity lemmas and took **35.2 s** (685 MB peak RSS), while the same
  case timed out at 60 s for the `2x6` and `3x4` variants.
- **A targeted, exact witness-expansion optimization was implemented.** For an uninterpreted
  function whose box has at most `WITNESS_EXPANSION_CUTOFF = 5` `*` regulators, `¬TrapSpace(X)`
  enumerates the concrete `2^k` input points instead of allocating fresh witness constants. The
  same applications are then reused across blockers, so lemmas do not keep accumulating. On
  `3x3` eager this reduced wall time from 35.2 s to **~0.2 s** and monotonicity lemmas from
  272,724 to **564**; `2x6` and `3x4` went from timeout to **~12 s** and **~7 s**.
- **Guarded `FnSpec` machinery was not implemented.** The observed blow-up is caused by fresh
  witness points of low/medium arity, which the exact expansion eliminates with a much smaller
  change. High-arity boxes (more than 5 `*` regulators) keep the compact fresh-witness encoding;
  the comprehensive BBM results below show whether any model in the benchmark set still triggers
  that path.

## Setup

- Machine: Linux container, 24 logical CPUs, 61.7 GB container memory limit. The recorded quick
  run used 60 s / 4096 MiB / 8 workers per case; the recorded full run used 45 s / 3072 MiB / 16
  workers per case.
- Quick profile: 30 task runs (4 synthetic cases across eager/lazy + 8 smallest BBM models
  concrete in eager/lazy and unknown-function in eager).
- Full profile: 463 task runs (10 synthetic case definitions across encodings + all 328 parseable
  concrete BBM models and 42 unknown-function fixed-point BBM variants for models with <= 15
  variables).
- Command for the recorded quick run:

  ```bash
  scripts/benchmark_maximal_trap_spaces.sh quick --bbm-dir /path/to/bbm \
      --timeout 60 --memory-mb 4096 --parallel 8
  ```

  The full run used the same script with `full`, the local BBM checkout, and
  `--timeout 45 --memory-mb 3072 --parallel 16`. Raw results are gitignored under `results/`; the
  tables below are the committed record.

Metrics are defined in the [README](./README.md): per-level outer `check_with_assumptions`
calls, actual Z3 calls, reported spaces, blockers and blocker size, fresh witness constants,
wall time, peak RSS (`VmHWM`), and lemma counts parsed from the existing solver INFO logs.

## Synthetic stress results

### Concrete OR-hub (fully specified update functions)

| Case | Encoding | Spaces | Checks | Time (s) | Peak RSS (MB) | Monotonicity lemmas | Trap-space spec lemmas |
|------|----------|-------:|-------:|---------:|--------------:|--------------------:|-----------------------:|
| 2x3 | eager | 9 | 16 | 0.017 | 36.9 | 0 | 0 |
| 2x3 | lazy | 9 | 16 | 0.013 | 37.0 | 0 | 0 |
| 3x3 | eager | 27 | 37 | 0.017 | 37.3 | 0 | 0 |
| 3x4 | eager | 64 | 77 | 0.035 | 37.7 | 0 | 0 |
| 4x4 | eager | 256 | 273 | 0.115 | 38.7 | 0 | 0 |

No instantiated lemmas are generated: the update functions are fully specified, so the trap-space
condition and `¬TrapSpace(X)` are expanded to quantifier-free formulas over the concrete
expressions. Work scales with the number of spaces (one blocker check per space plus one UNSAT
check per level).

### Identity levels

| Case | Encoding | Spaces | Levels | Checks | Time (s) |
|------|----------|-------:|-------:|-------:|---------:|
| n=30 | eager | 60 | 30 | 90 | 0.038 |
| n=30 | lazy | 60 | 30 | 90 | 0.039 |
| n=50 | eager | 100 | 50 | 150 | 0.071 |
| n=50 | lazy | 100 | 50 | 150 | 0.085 |

The `2n` maximal proper trap spaces are all at level 1; the remaining `n-1` levels issue one
UNSAT check each. Many levels are therefore cheap when no new spaces appear at them.

### Uninterpreted OR-hub: baseline vs witness expansion

The uninterpreted variant has more spaces than the single concrete network because enumeration
takes the union over all valid networks with the topology and two fixed-point constraints. Baseline
is the code before the witness-expansion optimization; “new” is the committed implementation
(`WITNESS_EXPANSION_CUTOFF = 5`). “apps” is the number of function applications in the
`¬TrapSpace(X)` parts of all blockers (baseline: one per fixed-output variable; new: including
concretely expanded points). Times are wall seconds; `timeout` means killed at the 60 s limit.

| Case | Encoding | Spaces | Baseline time | Baseline mono lemmas | Baseline TS spec lemmas | New time | New mono lemmas | New TS spec lemmas | New peak RSS (MB) |
|------|----------|-------:|--------------:|---------------------:|------------------------:|---------:|----------------:|-------------------:|------------------:|
| 2x3 | eager | 49 | 0.098 | 4,912 | 124 | 0.031 | 376 | 52 | 36.1 |
| 2x3 | lazy | 49 | 0.093 | 460 | 86 | 0.043 | 45 | 20 | 36.3 |
| 3x3 | eager | 343 | 35.188 | 272,724 | 942 | 0.181 | 564 | 78 | 37.8 |
| 3x3 | lazy | 343 | 11.517 | 13,864 | 780 | 0.192 | 58 | 30 | 37.5 |
| 2x6 | eager | 3,969 | timeout | - | - | 11.689 | 11,424 | 200 | 58.3 |
| 2x6 | lazy | 3,969 | timeout | - | - | 18.962 | 1,239 | 138 | 54.9 |
| 3x4 | eager | 3,375 | timeout | - | - | 7.072 | 1,680 | 120 | 50.2 |
| 3x4 | lazy | 3,375 | timeout | - | - | 8.590 | 225 | 57 | 49.4 |

Quantified encodings generated no instantiated lemmas (their work happens inside Z3); the
`2x3` quantified runs took 0.055–0.063 s. The baseline `3x3` eager run peaked at 685 MB, while the
optimized run uses ~38 MB.

**Trade-off.** Expansion increases the number of terms written into each blocker: for `2x6`,
the 3,969 blockers contain 107,982 application terms (that is why its formula terms are much
larger than the baseline would have been), but they refer to at most `2^arity` distinct points per
function, so the extension lemma sets stay bounded. Keeping the cutoff at 5 bounds each box to at
most 32 concrete points; a higher cutoff would make high-arity blockers unnecessarily large.
Lazy instantiation remains attractive for very large spaces because it only adds violated lemmas,
but after expansion eager is competitive or faster on these cases (e.g. 2x6: 11.7 s eager vs
19.0 s lazy) and has predictably small lemma counts.

## BBM results

BBM has 329 model directories; 328 contain a parseable `model.aeon`. The full run used a 45 s
timeout and a 3 GiB resident-memory limit per task (recorded in `run_info.txt`). Concrete models
ran with the eager encoding (and also lazy for the 45 models with <= 15 variables); the
unknown-function variant ran for 42 models with <= 15 variables that had at least one fixed
point (up to five fixed points per model, found with Z3; eager; lazy additionally for the 22 with
<= 10 variables). `variables` in these tables is the variable count reported by the parsed
network, which can include implicit input variables.

### Concrete BBM models

| Encoding | Tasks | ok | timeout | memory limit | error | Mean time ok (s) | Max RSS ok (MB) | Mean spaces ok | Mean monotonicity lemmas | Mean TS spec lemmas | Max TS spec lemmas |
|----------|------:|----:|--------:|-------------:|------:|-----------------:|----------------:|---------------:|--------------------------:|--------------------:|-------------------:|
| eager (all) | 328 | 279 | 46 | 2 | 1 | 3.690 | 1,253.9 | 21.9 | 0.0 | 17.7 | 150 |
| lazy (<= 15 vars) | 45 | 45 | 0 | 0 | 0 | 0.087 | 40.3 | 4.7 | 0.0 | 2.8 | 12 |

The 46 eager timeouts and two memory-limit kills are large models (several >100-variable models
finish in seconds while others hit the timeout). The single error is `bbm_304_concrete`
(VPR-YEAST-TOP-STRAIN-GOLDSTANDARD, 1,366 variables): Z3 returned `UNKNOWN: (incomplete
quantifiers)`. On the 45 small models where both encodings ran, eager and lazy produced identical
space sets, with essentially identical times (mean 0.085 s vs 0.087 s; max 0.282 s vs 0.275 s).

**Instantiated lemmas on concrete BBM models.** Fully specified update functions are inlined as
formulas without function symbols, so they produce **zero monotonicity lemmas**. However, BBM
models may keep uninterpreted variables without an explicit `$` function (free source/input
variables, and in some models also variables with regulators), so blockers still create function
applications for those uninterpreted variables and the trap-space extension adds specification
lemmas for them. The number is small and roughly linear
in the number of blockers: e.g. in the recorded run `bbm_113_concrete` has 159 spaces / 150 TS
spec lemmas, `bbm_195_concrete` 114 spaces / 110 TS spec lemmas (15 witness constants), and
`bbm_185_concrete` 11 spaces / 6 TS spec lemmas (24 witness constants); the 8 quick concrete
models average 0.5 TS spec lemmas, and across all 279 successful eager concrete runs the mean is
17.7 (max 150). The measured monotonicity lemma count is zero for every concrete BBM run,
including models where more than the free inputs are uninterpreted.

Successful concrete runs are output-bound: e.g. `bbm_113_concrete` returns 159 spaces after 341
Z3 checks in 21.0 s, `bbm_195_concrete` 114 spaces after 330 checks in 42.0 s, and the `bbm_315`
(45 variables) run returns 228 spaces after 273 checks in 17.4 s (with zero TS spec lemmas in that
model). Most small models return a handful of spaces in milliseconds (median 0.625 s over all 279
successful concrete runs).

### Unknown-function BBM models (topology + fixed points)

| Encoding | Tasks | ok | timeout | Mean time ok (s) | Median time ok (s) | Max RSS ok (MB) | Mean monotonicity lemmas | Mean TS spec lemmas |
|----------|------:|----:|--------:|-----------------:|-------------------:|----------------:|--------------------------:|--------------------:|
| eager | 42 | 42 | 0 | 1.320 | 0.031 | 179.7 | 6,172.0 | 284.5 |
| lazy | 22 | 21 | 1 | 0.108 | 0.013 | 38.8 | 130.3 | 51.9 |

The only timeout is `bbm_314_unknown` (HUMAN-GONADAL-SEX-DETERMINATION-REDUCED, 10 variables) for
lazy; with up to five fixed points eager finished all 42 variants. On the 21 cases where both
encodings finished, eager was faster (mean 0.066 s vs 0.108 s; max 0.527 s vs 1.091 s) although
lazy generated fewer lemmas (mean 1,556 vs 130 monotonicity lemmas). With five fixed points, 23 of
the 42 eager cases have zero proper maximal trap spaces (the constraints leave only the excluded
universal space), which pulls the median space count to 0.

Most unknown-function cases are still fast (median 0.031 s eager), but a few become hard because
they have many spaces or dense update topology:

| Case | Vars | Spaces | Time (s) | Monotonicity lemmas | TS spec lemmas | Peak RSS (MB) |
|------|-----:|-------:|---------:|--------------------:|---------------:|--------------:|
| `bbm_181_unknown` (MULTILEVEL-CELL-CYCLE) | 13 | 2,235 | 23.12 | 129,484 | 1,724 | 179.7 |
| `bbm_281_unknown` (EMT-SWITCH) | 12 | 1,749 | 2.43 | 0 | 426 | 44.1 |
| `bbm_271_unknown` | 11 | 502 | 2.61 | 42,954 | 1,018 | 65.2 |
| `bbm_198_unknown` | 11 | 84 | 0.88 | 37,760 | 980 | 65.4 |
| `bbm_010_unknown` | 15 | 0 | 0.03 | 1,006 | 204 | 35.6 |
| `synthetic_uninterpreted_or_hub_2x6` | 14 | 3,969 | 11.69 | 11,424 | 200 | 58.3 |

For `bbm_181_unknown`, an exploratory lazy run took 44.6 s (6,944 monotonicity lemmas), and a
quantified-individual run did not finish within 90 s. With `WITNESS_EXPANSION_CUTOFF = 5`, witness
expansion materialises at most `2^5 = 32` concrete application points per function; boxes with
more than 5 `*` regulators (the dense model has variables with up to 8 regulators) take the
fresh-witness path instead. That is exactly what the blocker statistics show for this case: only
203 fresh witness constants and 160 fresh witness argument positions in total. The large eager
lemma count therefore comes from the finite but already expanded concrete points: the eager
monotonicity extension emits a lemma for every comparable pair of distinct application points
(quadratic in their number), even when all points are concrete constants.

**The cutoff was a compromise, not tuned to an optimum.** Measured cutoff sensitivity on
`bbm_181_unknown` eager (which has only two fixed points, so the cases are unchanged): cutoff 2
exceeded 85 s and 1.38 GB (killed); cutoff 4 took 53.6 s with ~201k monotonicity lemmas; cutoff 5
took 25.7 s with 129k in an isolated run (23.1 s in the recorded full run); cutoff 6 took 16.5 s
with 123k and cutoff 7–8 took 15.6 s with 121k (re-measured at cutoff 8 on the current case:
15.8 s / 120,526 lemmas). Larger cutoffs help this dense model, but can hurt lower-arity boxes
with many expanded points: on the earlier two-fixed-point `bbm_010_unknown`, cutoff 8 increased
time from 0.23 s to 0.35 s and monotonicity lemmas from 12,786 to 26,166. After raising the fixed
point limit to five, that case is tiny at both cutoffs (0.025 s / 1,006 lemmas at cutoff 8). We
kept cutoff 5 as a defensible middle ground; changing it should be evaluated on the benchmark set
rather than assumed to be an improvement.

## Findings and recommendations

1. **Output size dominates.** Concrete models and small-space instances finish in milliseconds;
   the cost grows with the number of maximal trap spaces and the number of levels, each of which
   needs solver checks. A solution limit or streaming callback remains the practical control for
   unexpected output explosion.
2. **The fresh-witness hypothesis is confirmed for uninterpreted functions.** On fully specified
   synthetic models witness applications are inlined without lemmas; on BBM concrete models the
   uninterpreted input functions produce only a small number of trap-space specification lemmas
   (no monotonicity lemmas); on unknown-function variants they produce substantial monotonicity
   and trap-space lemmas. The bounded witness expansion gives an exact, low-complexity improvement
   with strong measured gains; the existing exhaustive oracle tests pass unchanged (and now
   exercise both the expanded and fresh-witness paths).
3. **No guarded `FnSpec` encoding was added.** It would be a larger change across `FnSpec` and
   three trap-space/monotonicity encodings, and the measured low/medium-arity bottleneck is
   already addressed. If future models with high in-degree and many `*` regulators show lemma
   growth from the remaining fresh-witness path, that would be the next thing to evaluate.
4. **Benchmarks stay manual.** `scripts/benchmark_maximal_trap_spaces.sh` is the single entry point
   (`quick` for smoke runs, `full` with timeouts/memory limits for comprehensive runs); CI
   continues to run correctness tests only.

## Limitations

- Log-derived lemma counts depend on the current solver INFO message wording (same caveat as
  `data/benchmarks/collect_stats.py`); per-level check/spaces/blocker numbers come from direct
  instrumentation and structured JSON, not logs.
- The BBM unknown-function variants only include models with at most 15 variables (fixed points
  are found with Z3, up to five per model); the limit keeps the comprehensive case set and its
  runtime bounded, not the fixed-point search itself.
- The benchmark harness uses `/proc` for peak memory and memory-limit enforcement and is therefore
  Linux-only.
- The full profile is bounded by per-case timeouts; models that hit the timeout are reported as
  such rather than extrapolated.
