# Maximal trap space benchmark report

Generated from `results.csv` and `run_info.txt` by `bench_maximal_trap_spaces report`; this file records the last observed run of the internal benchmark harness (not run in CI). Selected result tables (`results.csv`, `summary.csv`, `run_info.txt`) are committed under `results/<run>/`; per-case JSON, logs and level CSVs are gitignored.

## Run configuration

- Tasks: 680 (ok 576, timeout 89, memory limit 4, error 11)
- Per-case limits: timeout 60 s, memory 3072 MiB, max solutions 100000, witness expansion cutoff 5, parallel 16

`ok` means the enumeration finished (possibly at the configured solution cap; see the `capped` column in the summary). `timeout` and `memory` were stopped by the per-case limits. `time per trap space` is wall time divided by the number of reported spaces and is blank/`-` when no spaces were reported.

## Synthetic results

| Case | Encoding | Status | Vars | Spaces | Time (s) | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|--------|-----:|-------:|---------:|---------------:|----------:|------------:|---------------:|--------------:|

## Concrete BBM models

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 340 | 289 | 44 | 2 | 5 | 0 | 4.395 | 0.598 | 13.7 | 0.455876 | 0.0 | 0.0 | 0 | 2500.3 |
| instantiated-lazy | 340 | 287 | 45 | 2 | 6 | 0 | 4.362 | 0.563 | 13.9 | 0.320297 | 0.0 | 0.0 | 0 | 2500.4 |

## Unknown-function BBM models (topology + fixed points)

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|

## Non-timeout failures

| Task | Group | Status | Error |
|------|-------|--------|-------|
| bbm_243_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_243_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_252_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_252_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_253_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3219036 KiB > 3145728 KiB) |
| bbm_253_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3179348 KiB > 3145728 KiB) |
| bbm_302_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_302_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_303_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_303_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_304_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_304_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_305_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_322_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3220548 KiB > 3145728 KiB) |
| bbm_322_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3257740 KiB > 3145728 KiB) |

## Slowest successful cases (top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_330_concrete | instantiated-lazy | 59.210 | 80 | 0.740122 | 324 | 0 | 0 | 114.234 |
| bbm_283_concrete | instantiated-eager | 57.349 | 23 | 2.493430 | 173 | 0 | 0 | 278.938 |
| bbm_284_concrete | instantiated-lazy | 57.322 | 21 | 2.729629 | 142 | 0 | 0 | 168.516 |
| bbm_330_concrete | instantiated-eager | 52.149 | 80 | 0.651869 | 324 | 0 | 0 | 115.160 |
| bbm_078_concrete | instantiated-eager | 52.039 | 14 | 3.717089 | 178 | 0 | 0 | 150.457 |
| bbm_146_concrete | instantiated-eager | 49.559 | 11 | 4.505355 | 61 | 0 | 0 | 2500.285 |
| bbm_246_concrete | instantiated-lazy | 49.192 | 20 | 2.459596 | 188 | 0 | 0 | 94.418 |
| bbm_331_concrete | instantiated-lazy | 48.923 | 73 | 0.670175 | 276 | 0 | 0 | 102.395 |
| bbm_331_concrete | instantiated-eager | 47.902 | 73 | 0.656192 | 276 | 0 | 0 | 102.738 |
| bbm_231_concrete | instantiated-lazy | 47.866 | 14 | 3.418985 | 131 | 0 | 0 | 96.684 |

## Highest time per trap space (successful, spaces > 0; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_210_concrete | instantiated-eager | 36.627 | 1 | 36.626750 | 145 | 0 | 0 | 105.828 |
| bbm_161_concrete | instantiated-eager | 9.635 | 2 | 4.817701 | 98 | 0 | 0 | 60.414 |
| bbm_146_concrete | instantiated-eager | 49.559 | 11 | 4.505355 | 61 | 0 | 0 | 2500.285 |
| bbm_146_concrete | instantiated-lazy | 47.671 | 11 | 4.333744 | 61 | 0 | 0 | 2500.430 |
| bbm_204_concrete | instantiated-lazy | 4.231 | 1 | 4.230841 | 78 | 0 | 0 | 64.016 |
| bbm_161_concrete | instantiated-lazy | 8.363 | 2 | 4.181421 | 98 | 0 | 0 | 61.012 |
| bbm_145_concrete | instantiated-eager | 3.840 | 1 | 3.839571 | 63 | 0 | 0 | 46.547 |
| bbm_078_concrete | instantiated-eager | 52.039 | 14 | 3.717089 | 178 | 0 | 0 | 150.457 |
| bbm_041_concrete | instantiated-eager | 40.707 | 11 | 3.700652 | 142 | 0 | 0 | 115.637 |
| bbm_204_concrete | instantiated-eager | 3.601 | 1 | 3.601395 | 78 | 0 | 0 | 64.859 |

## Most reported trap spaces (successful; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_315_concrete | instantiated-eager | 12.716 | 228 | 0.055771 | 273 | 0 | 0 | 148.684 |
| bbm_315_concrete | instantiated-lazy | 13.598 | 228 | 0.059641 | 273 | 0 | 0 | 149.004 |
| bbm_124_concrete | instantiated-eager | 33.127 | 134 | 0.247220 | 386 | 0 | 0 | 62.141 |
| bbm_124_concrete | instantiated-lazy | 37.027 | 134 | 0.276323 | 386 | 0 | 0 | 62.023 |
| bbm_122_concrete | instantiated-eager | 40.447 | 94 | 0.430288 | 262 | 0 | 0 | 154.352 |
| bbm_122_concrete | instantiated-lazy | 24.560 | 94 | 0.261282 | 262 | 0 | 0 | 153.547 |
| bbm_113_concrete | instantiated-eager | 16.774 | 84 | 0.199692 | 266 | 0 | 0 | 90.559 |
| bbm_113_concrete | instantiated-lazy | 16.184 | 84 | 0.192671 | 266 | 0 | 0 | 90.223 |
| bbm_330_concrete | instantiated-eager | 52.149 | 80 | 0.651869 | 324 | 0 | 0 | 115.160 |
| bbm_330_concrete | instantiated-lazy | 59.210 | 80 | 0.740122 | 324 | 0 | 0 | 114.234 |

## Short meta analysis

The tables above are generated directly from the run's `results.csv`. Concrete BBM models with explicit functions complete quickly and stay output-bound, while the uninterpreted-function variants generate instantiated trap-space and monotonicity lemmas. Time per trap space separates genuinely expensive runs from runs that are merely reporting many spaces; the per-level breakdown for each case is in the gitignored `<task_id>_levels.csv` files.
