# Maximal trap space benchmark report

Generated from `results.csv` and `run_info.txt` by `bench_maximal_trap_spaces report`; this file records the last observed run of the internal benchmark harness (not run in CI). Raw results are gitignored under `results/`.

## Run configuration

- Tasks: 750 (ok 680, timeout 67, memory limit 2, error 1)
- Per-case limits: timeout 60 s, memory 3072 MiB, max solutions 100000, parallel 16

`ok` means the enumeration finished (possibly at the configured solution cap; see the `capped` column in the summary). `timeout` and `memory` were stopped by the per-case limits. `time per trap space` is wall time divided by the number of reported spaces and is blank/`-` when no spaces were reported.

## Synthetic results

| Case | Encoding | Status | Vars | Spaces | Time (s) | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|--------|-----:|-------:|---------:|---------------:|----------:|------------:|---------------:|--------------:|
| synthetic_concrete_or_hub_2x3 | instantiated-eager | ok | 8 | 9 | 0.011 | 0.001276 | 16 | 0 | 0 | 36.926 |
| synthetic_concrete_or_hub_2x3 | instantiated-lazy | ok | 8 | 9 | 0.017 | 0.001915 | 16 | 0 | 0 | 37.609 |
| synthetic_concrete_or_hub_2x3 | quantified-individual | ok | 8 | 9 | 0.013 | 0.001403 | 16 | 0 | 0 | 37.184 |
| synthetic_concrete_or_hub_2x3 | quantified-merge | ok | 8 | 9 | 0.011 | 0.001189 | 16 | 0 | 0 | 37.223 |
| synthetic_concrete_or_hub_3x3 | instantiated-eager | ok | 12 | 27 | 0.016 | 0.000598 | 37 | 0 | 0 | 37.480 |
| synthetic_concrete_or_hub_3x3 | instantiated-lazy | ok | 12 | 27 | 0.026 | 0.000967 | 37 | 0 | 0 | 37.945 |
| synthetic_concrete_or_hub_3x3 | quantified-individual | ok | 12 | 27 | 0.027 | 0.000982 | 37 | 0 | 0 | 37.348 |
| synthetic_concrete_or_hub_3x3 | quantified-merge | ok | 12 | 27 | 0.016 | 0.000591 | 37 | 0 | 0 | 37.512 |
| synthetic_concrete_or_hub_3x4 | instantiated-eager | ok | 15 | 64 | 0.029 | 0.000451 | 77 | 0 | 0 | 37.562 |
| synthetic_concrete_or_hub_3x4 | instantiated-lazy | ok | 15 | 64 | 0.035 | 0.000551 | 77 | 0 | 0 | 37.723 |
| synthetic_concrete_or_hub_4x4 | instantiated-eager | ok | 20 | 256 | 0.096 | 0.000376 | 273 | 0 | 0 | 39.234 |
| synthetic_concrete_or_hub_4x4 | instantiated-lazy | ok | 20 | 256 | 0.103 | 0.000402 | 273 | 0 | 0 | 39.016 |
| synthetic_identity_levels_n30 | instantiated-eager | ok | 30 | 60 | 0.030 | 0.000493 | 90 | 0 | 0 | 36.629 |
| synthetic_identity_levels_n30 | instantiated-lazy | ok | 30 | 60 | 0.037 | 0.000619 | 90 | 0 | 0 | 35.973 |
| synthetic_identity_levels_n50 | instantiated-eager | ok | 50 | 100 | 0.083 | 0.000833 | 150 | 0 | 0 | 36.480 |
| synthetic_identity_levels_n50 | instantiated-lazy | ok | 50 | 100 | 0.074 | 0.000744 | 150 | 0 | 0 | 36.898 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-eager | ok | 8 | 49 | 0.028 | 0.000569 | 56 | 376 | 52 | 36.535 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-lazy | ok | 8 | 49 | 0.029 | 0.000584 | 74 | 45 | 20 | 36.629 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-individual | ok | 8 | 49 | 0.048 | 0.000981 | 56 | 0 | 0 | 36.637 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-merge | ok | 8 | 49 | 0.060 | 0.001229 | 56 | 0 | 0 | 37.387 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | ok | 14 | 3969 | 12.828 | 0.003232 | 3982 | 11424 | 200 | 58.527 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | ok | 14 | 3969 | 21.891 | 0.005515 | 4218 | 1239 | 138 | 55.348 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-eager | ok | 12 | 343 | 0.158 | 0.000462 | 353 | 564 | 78 | 37.617 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-lazy | ok | 12 | 343 | 0.226 | 0.000659 | 380 | 58 | 30 | 37.617 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | ok | 15 | 3375 | 5.439 | 0.001612 | 3388 | 1680 | 120 | 50.660 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | ok | 15 | 3375 | 7.627 | 0.002260 | 3459 | 225 | 57 | 49.605 |

## Concrete BBM models

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 328 | 284 | 41 | 2 | 1 | 0 | 4.522 | 0.775 | 23.2 | 0.406557 | 0.0 | 19.1 | 266 | 1253.9 |
| instantiated-lazy | 45 | 45 | 0 | 0 | 0 | 0 | 0.086 | 0.069 | 4.7 | 0.026563 | 0.0 | 2.8 | 12 | 40.1 |

## Unknown-function BBM models (topology + fixed points)

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 328 | 302 | 26 | 0 | 0 | 0 | 0.873 | 0.063 | 48.7 | 0.004855 | 7545.2 | 1695.4 | 55416 | 2195.6 |
| instantiated-lazy | 23 | 23 | 0 | 0 | 0 | 0 | 1.613 | 0.015 | 273.4 | 0.003195 | 116.8 | 78.9 | 678 | 75.3 |

## Non-timeout failures

| Task | Group | Status | Error |
|------|-------|--------|-------|
| bbm_253_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3256560 KiB > 3145728 KiB) |
| bbm_304_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_322_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3152604 KiB > 3145728 KiB) |

## Slowest successful cases (top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_240_concrete | instantiated-eager | 55.809 | 105 | 0.531518 | 354 | 0 | 104 | 157.477 |
| bbm_269_concrete | instantiated-eager | 52.830 | 97 | 0.544640 | 300 | 0 | 94 | 267.090 |
| bbm_210_concrete | instantiated-eager | 49.335 | 1 | 49.335285 | 145 | 0 | 0 | 105.012 |
| bbm_195_concrete | instantiated-eager | 48.108 | 114 | 0.421997 | 330 | 0 | 110 | 157.523 |
| bbm_181_unknown | instantiated-eager | 44.256 | 2235 | 0.019801 | 2248 | 129484 | 1724 | 179.816 |
| bbm_039_concrete | instantiated-eager | 39.346 | 51 | 0.771484 | 189 | 0 | 28 | 173.734 |
| bbm_314_unknown | instantiated-lazy | 35.005 | 5479 | 0.006389 | 5813 | 0 | 678 | 75.293 |
| bbm_002_concrete | instantiated-eager | 34.320 | 20 | 1.715992 | 159 | 0 | 18 | 264.766 |
| bbm_132_concrete | instantiated-eager | 34.101 | 63 | 0.541284 | 211 | 0 | 38 | 160.410 |
| bbm_253_unknown | instantiated-eager | 32.842 | 0 | - | 298 | 271824 | 12690 | 2195.590 |

## Highest time per trap space (successful, spaces > 0; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_210_concrete | instantiated-eager | 49.335 | 1 | 49.335285 | 145 | 0 | 0 | 105.012 |
| bbm_204_concrete | instantiated-eager | 12.600 | 2 | 6.300008 | 79 | 0 | 2 | 89.355 |
| bbm_151_concrete | instantiated-eager | 29.525 | 7 | 4.217808 | 140 | 0 | 6 | 168.977 |
| bbm_152_concrete | instantiated-eager | 25.408 | 7 | 3.629767 | 60 | 0 | 6 | 608.191 |
| bbm_161_concrete | instantiated-eager | 11.049 | 4 | 2.762318 | 100 | 0 | 4 | 87.352 |
| bbm_075_concrete | instantiated-eager | 5.037 | 2 | 2.518686 | 49 | 0 | 0 | 91.211 |
| bbm_209_concrete | instantiated-eager | 27.239 | 13 | 2.095287 | 100 | 0 | 4 | 153.840 |
| bbm_159_concrete | instantiated-eager | 31.134 | 17 | 1.831390 | 56 | 0 | 16 | 1253.914 |
| bbm_002_concrete | instantiated-eager | 34.320 | 20 | 1.715992 | 159 | 0 | 18 | 264.766 |
| bbm_148_concrete | instantiated-eager | 15.109 | 11 | 1.373506 | 94 | 0 | 0 | 63.766 |

## Most reported trap spaces (successful; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_314_unknown | instantiated-eager | 24.624 | 5479 | 0.004494 | 5489 | 0 | 1242 | 75.539 |
| bbm_314_unknown | instantiated-lazy | 35.005 | 5479 | 0.006389 | 5813 | 0 | 678 | 75.293 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | 12.828 | 3969 | 0.003232 | 3982 | 11424 | 200 | 58.527 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | 21.891 | 3969 | 0.005515 | 4218 | 1239 | 138 | 55.348 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | 5.439 | 3375 | 0.001612 | 3388 | 1680 | 120 | 50.660 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | 7.627 | 3375 | 0.002260 | 3459 | 225 | 57 | 49.605 |
| bbm_181_unknown | instantiated-eager | 44.256 | 2235 | 0.019801 | 2248 | 129484 | 1724 | 179.816 |
| bbm_281_unknown | instantiated-eager | 2.744 | 1749 | 0.001569 | 1761 | 0 | 426 | 44.465 |
| bbm_276_unknown | instantiated-eager | 6.903 | 1701 | 0.004058 | 1732 | 0 | 424 | 50.824 |
| bbm_145_unknown | instantiated-eager | 8.422 | 751 | 0.011214 | 813 | 2932 | 646 | 53.184 |

## Short meta analysis

The tables above are generated directly from the run's `results.csv`. Concrete BBM models with explicit functions complete quickly and stay output-bound, while the uninterpreted-function variants generate instantiated trap-space and monotonicity lemmas. Time per trap space separates genuinely expensive runs from runs that are merely reporting many spaces; the per-level breakdown for each case is in the gitignored `<task_id>_levels.csv` files.
