# Maximal trap space benchmark report

Generated from `results.csv` and `run_info.txt` by `bench_maximal_trap_spaces report`; this file records the last observed run of the internal benchmark harness (not run in CI). Selected result tables (`results.csv`, `summary.csv`, `run_info.txt`) are committed under `results/<run>/`; per-case JSON, logs and level CSVs are gitignored.

## Run configuration

- Tasks: 1386 (ok 1069, timeout 307, memory limit 10, error 0)
- Per-case limits: timeout 60 s, memory 3072 MiB, max solutions 100000, witness expansion cutoff 5, parallel 16

`ok` means the enumeration finished (possibly at the configured solution cap; see the `capped` column in the summary). `timeout` and `memory` were stopped by the per-case limits. `time per trap space` is wall time divided by the number of reported spaces and is blank/`-` when no spaces were reported.

## Synthetic results

| Case | Encoding | Status | Vars | Spaces | Time (s) | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|--------|-----:|-------:|---------:|---------------:|----------:|------------:|---------------:|--------------:|
| synthetic_concrete_or_hub_2x3 | instantiated-eager | ok | 8 | 9 | 0.018 | 0.002032 | 16 | 0 | 0 | 37.301 |
| synthetic_concrete_or_hub_2x3 | instantiated-lazy | ok | 8 | 9 | 0.013 | 0.001406 | 16 | 0 | 0 | 36.949 |
| synthetic_concrete_or_hub_2x3 | quantified-individual | ok | 8 | 9 | 0.016 | 0.001811 | 16 | 0 | 0 | 37.504 |
| synthetic_concrete_or_hub_2x3 | quantified-merge | ok | 8 | 9 | 0.012 | 0.001379 | 16 | 0 | 0 | 37.125 |
| synthetic_concrete_or_hub_3x3 | instantiated-eager | ok | 12 | 27 | 0.018 | 0.000664 | 37 | 0 | 0 | 37.305 |
| synthetic_concrete_or_hub_3x3 | instantiated-lazy | ok | 12 | 27 | 0.024 | 0.000882 | 37 | 0 | 0 | 37.473 |
| synthetic_concrete_or_hub_3x3 | quantified-individual | ok | 12 | 27 | 0.016 | 0.000581 | 37 | 0 | 0 | 37.500 |
| synthetic_concrete_or_hub_3x3 | quantified-merge | ok | 12 | 27 | 0.017 | 0.000626 | 37 | 0 | 0 | 37.445 |
| synthetic_concrete_or_hub_3x4 | instantiated-eager | ok | 15 | 64 | 0.028 | 0.000434 | 77 | 0 | 0 | 37.555 |
| synthetic_concrete_or_hub_3x4 | instantiated-lazy | ok | 15 | 64 | 0.027 | 0.000425 | 77 | 0 | 0 | 38.016 |
| synthetic_concrete_or_hub_4x4 | instantiated-eager | ok | 20 | 256 | 0.097 | 0.000377 | 273 | 0 | 0 | 38.785 |
| synthetic_concrete_or_hub_4x4 | instantiated-lazy | ok | 20 | 256 | 0.096 | 0.000376 | 273 | 0 | 0 | 38.840 |
| synthetic_identity_levels_n30 | instantiated-eager | ok | 30 | 60 | 0.044 | 0.000735 | 90 | 0 | 0 | 36.180 |
| synthetic_identity_levels_n30 | instantiated-lazy | ok | 30 | 60 | 0.047 | 0.000775 | 90 | 0 | 0 | 36.629 |
| synthetic_identity_levels_n50 | instantiated-eager | ok | 50 | 100 | 0.066 | 0.000656 | 150 | 0 | 0 | 36.707 |
| synthetic_identity_levels_n50 | instantiated-lazy | ok | 50 | 100 | 0.084 | 0.000837 | 150 | 0 | 0 | 36.879 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-eager | ok | 8 | 49 | 0.028 | 0.000571 | 56 | 376 | 52 | 36.367 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-lazy | ok | 8 | 49 | 0.044 | 0.000903 | 78 | 46 | 20 | 36.094 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-individual | ok | 8 | 49 | 0.054 | 0.001109 | 56 | 0 | 0 | 37.148 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-merge | ok | 8 | 49 | 0.052 | 0.001055 | 56 | 0 | 0 | 37.480 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | ok | 14 | 3969 | 6.709 | 0.001690 | 3982 | 11424 | 200 | 53.934 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | ok | 14 | 3969 | 16.571 | 0.004175 | 4338 | 861 | 138 | 50.578 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-eager | ok | 12 | 343 | 0.144 | 0.000419 | 353 | 564 | 78 | 37.781 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-lazy | ok | 12 | 343 | 0.216 | 0.000629 | 381 | 74 | 30 | 37.539 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | ok | 15 | 3375 | 5.829 | 0.001727 | 3388 | 1680 | 120 | 49.012 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | ok | 15 | 3375 | 5.423 | 0.001607 | 3501 | 215 | 57 | 48.422 |

## Concrete BBM models

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 340 | 335 | 0 | 5 | 0 | 0 | 0.767 | 0.063 | 19.5 | 0.037068 | 0.0 | 0.0 | 0 | 941.6 |
| instantiated-lazy | 340 | 335 | 0 | 5 | 0 | 0 | 0.759 | 0.071 | 19.5 | 0.035892 | 0.0 | 0.0 | 0 | 941.6 |

## Unknown-function BBM models (topology + fixed points)

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 340 | 190 | 150 | 0 | 0 | 0 | 2.313 | 0.146 | 264.3 | 0.009467 | 2573.7 | 621.8 | 7232 | 114.5 |
| instantiated-lazy | 340 | 183 | 157 | 0 | 0 | 0 | 3.186 | 0.375 | 229.7 | 0.024579 | 335.5 | 254.8 | 2460 | 113.8 |

## Non-timeout failures

| Task | Group | Status | Error |
|------|-------|--------|-------|
| bbm_253_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3168528 KiB > 3145728 KiB) |
| bbm_253_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3182264 KiB > 3145728 KiB) |
| bbm_305_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3194360 KiB > 3145728 KiB) |
| bbm_305_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3152624 KiB > 3145728 KiB) |
| bbm_306_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3221396 KiB > 3145728 KiB) |
| bbm_306_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3169424 KiB > 3145728 KiB) |
| bbm_307_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3147284 KiB > 3145728 KiB) |
| bbm_307_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3254820 KiB > 3145728 KiB) |
| bbm_322_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3180772 KiB > 3145728 KiB) |
| bbm_322_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3221760 KiB > 3145728 KiB) |

## Slowest successful cases (top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_001_unknown | instantiated-lazy | 40.618 | 85 | 0.477857 | 1143 | 1156 | 1198 | 78.098 |
| bbm_144_unknown | instantiated-lazy | 37.022 | 341 | 0.108570 | 1570 | 0 | 2460 | 113.836 |
| bbm_120_unknown | instantiated-lazy | 36.819 | 604 | 0.060958 | 1412 | 2981 | 900 | 77.262 |
| bbm_066_unknown | instantiated-lazy | 36.776 | 1173 | 0.031352 | 1684 | 1062 | 361 | 49.547 |
| bbm_314_unknown | instantiated-lazy | 36.506 | 5479 | 0.006663 | 5732 | 0 | 678 | 76.086 |
| bbm_272_unknown | instantiated-eager | 36.278 | 3621 | 0.010019 | 3651 | 6862 | 608 | 77.414 |
| bbm_316_concrete | instantiated-eager | 35.708 | 27 | 1.322502 | 50 | 0 | 0 | 651.441 |
| bbm_300_unknown | instantiated-eager | 34.705 | 2168 | 0.016008 | 2279 | 13332 | 1278 | 100.871 |
| bbm_316_concrete | instantiated-lazy | 34.450 | 27 | 1.275935 | 50 | 0 | 0 | 650.867 |
| bbm_181_unknown | instantiated-lazy | 34.410 | 2235 | 0.015396 | 3419 | 2860 | 649 | 51.738 |

## Highest time per trap space (successful, spaces > 0; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_316_concrete | instantiated-eager | 35.708 | 27 | 1.322502 | 50 | 0 | 0 | 651.441 |
| bbm_316_concrete | instantiated-lazy | 34.450 | 27 | 1.275935 | 50 | 0 | 0 | 650.867 |
| bbm_251_concrete | instantiated-lazy | 4.328 | 4 | 1.081901 | 121 | 0 | 0 | 464.492 |
| bbm_079_concrete | instantiated-eager | 14.667 | 14 | 1.047671 | 211 | 0 | 0 | 521.359 |
| bbm_251_concrete | instantiated-eager | 3.678 | 4 | 0.919382 | 121 | 0 | 0 | 464.746 |
| bbm_079_concrete | instantiated-lazy | 8.692 | 14 | 0.620867 | 211 | 0 | 0 | 521.250 |
| bbm_254_concrete | instantiated-eager | 4.481 | 9 | 0.497855 | 188 | 0 | 0 | 254.938 |
| bbm_075_concrete | instantiated-eager | 0.977 | 2 | 0.488411 | 49 | 0 | 0 | 71.559 |
| bbm_001_unknown | instantiated-lazy | 40.618 | 85 | 0.477857 | 1143 | 1156 | 1198 | 78.098 |
| bbm_256_concrete | instantiated-eager | 9.351 | 20 | 0.467545 | 333 | 0 | 0 | 900.180 |

## Most reported trap spaces (successful; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_314_unknown | instantiated-eager | 27.603 | 5479 | 0.005038 | 5489 | 0 | 1242 | 75.594 |
| bbm_314_unknown | instantiated-lazy | 36.506 | 5479 | 0.006663 | 5732 | 0 | 678 | 76.086 |
| bbm_340_unknown | instantiated-eager | 14.418 | 5043 | 0.002859 | 5054 | 0 | 558 | 57.102 |
| bbm_340_unknown | instantiated-lazy | 15.802 | 5043 | 0.003133 | 5172 | 0 | 314 | 56.953 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | 6.709 | 3969 | 0.001690 | 3982 | 11424 | 200 | 53.934 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | 16.571 | 3969 | 0.004175 | 4338 | 861 | 138 | 50.578 |
| bbm_272_unknown | instantiated-eager | 36.278 | 3621 | 0.010019 | 3651 | 6862 | 608 | 77.414 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | 5.829 | 3375 | 0.001727 | 3388 | 1680 | 120 | 49.012 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | 5.423 | 3375 | 0.001607 | 3501 | 215 | 57 | 48.422 |
| bbm_297_unknown | instantiated-eager | 13.381 | 2556 | 0.005235 | 2585 | 0 | 642 | 54.770 |

## Short meta analysis

The tables above are generated directly from the run's `results.csv`. Concrete BBM models with explicit functions complete quickly and stay output-bound, while the uninterpreted-function variants generate instantiated trap-space and monotonicity lemmas. Time per trap space separates genuinely expensive runs from runs that are merely reporting many spaces; the per-level breakdown for each case is in the gitignored `<task_id>_levels.csv` files.
