# Maximal trap space benchmark report

Generated from `results.csv` and `run_info.txt` by `bench_maximal_trap_spaces report`; this file records the last observed run of the internal benchmark harness (not run in CI). Raw results are gitignored under `results/`.

## Run configuration

- Tasks: 1338 (ok 941, timeout 381, memory limit 4, error 12)
- Per-case limits: timeout 60 s, memory 3072 MiB, max solutions 100000, witness expansion cutoff 5, parallel 16

`ok` means the enumeration finished (possibly at the configured solution cap; see the `capped` column in the summary). `timeout` and `memory` were stopped by the per-case limits. `time per trap space` is wall time divided by the number of reported spaces and is blank/`-` when no spaces were reported.

## Synthetic results

| Case | Encoding | Status | Vars | Spaces | Time (s) | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|--------|-----:|-------:|---------:|---------------:|----------:|------------:|---------------:|--------------:|
| synthetic_concrete_or_hub_2x3 | instantiated-eager | ok | 8 | 9 | 0.014 | 0.001505 | 16 | 0 | 0 | 37.566 |
| synthetic_concrete_or_hub_2x3 | instantiated-lazy | ok | 8 | 9 | 0.012 | 0.001385 | 16 | 0 | 0 | 37.730 |
| synthetic_concrete_or_hub_2x3 | quantified-individual | ok | 8 | 9 | 0.017 | 0.001913 | 16 | 0 | 0 | 37.254 |
| synthetic_concrete_or_hub_2x3 | quantified-merge | ok | 8 | 9 | 0.016 | 0.001803 | 16 | 0 | 0 | 37.488 |
| synthetic_concrete_or_hub_3x3 | instantiated-eager | ok | 12 | 27 | 0.023 | 0.000837 | 37 | 0 | 0 | 37.711 |
| synthetic_concrete_or_hub_3x3 | instantiated-lazy | ok | 12 | 27 | 0.023 | 0.000861 | 37 | 0 | 0 | 37.680 |
| synthetic_concrete_or_hub_3x3 | quantified-individual | ok | 12 | 27 | 0.014 | 0.000535 | 37 | 0 | 0 | 37.883 |
| synthetic_concrete_or_hub_3x3 | quantified-merge | ok | 12 | 27 | 0.026 | 0.000974 | 37 | 0 | 0 | 37.465 |
| synthetic_concrete_or_hub_3x4 | instantiated-eager | ok | 15 | 64 | 0.026 | 0.000399 | 77 | 0 | 0 | 37.844 |
| synthetic_concrete_or_hub_3x4 | instantiated-lazy | ok | 15 | 64 | 0.029 | 0.000454 | 77 | 0 | 0 | 37.754 |
| synthetic_concrete_or_hub_4x4 | instantiated-eager | ok | 20 | 256 | 0.106 | 0.000416 | 273 | 0 | 0 | 38.980 |
| synthetic_concrete_or_hub_4x4 | instantiated-lazy | ok | 20 | 256 | 0.100 | 0.000389 | 273 | 0 | 0 | 39.008 |
| synthetic_identity_levels_n30 | instantiated-eager | ok | 30 | 60 | 0.031 | 0.000525 | 90 | 0 | 0 | 36.512 |
| synthetic_identity_levels_n30 | instantiated-lazy | ok | 30 | 60 | 0.051 | 0.000849 | 90 | 0 | 0 | 36.102 |
| synthetic_identity_levels_n50 | instantiated-eager | ok | 50 | 100 | 0.068 | 0.000680 | 150 | 0 | 0 | 36.852 |
| synthetic_identity_levels_n50 | instantiated-lazy | ok | 50 | 100 | 0.076 | 0.000757 | 150 | 0 | 0 | 37.078 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-eager | ok | 8 | 49 | 0.023 | 0.000476 | 56 | 376 | 52 | 36.168 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-lazy | ok | 8 | 49 | 0.042 | 0.000849 | 74 | 45 | 20 | 36.105 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-individual | ok | 8 | 49 | 0.038 | 0.000779 | 56 | 0 | 0 | 36.770 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-merge | ok | 8 | 49 | 0.067 | 0.001371 | 56 | 0 | 0 | 37.480 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | ok | 14 | 3969 | 10.324 | 0.002601 | 3982 | 11424 | 200 | 58.457 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | ok | 14 | 3969 | 18.845 | 0.004748 | 4218 | 1239 | 138 | 55.625 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-eager | ok | 12 | 343 | 0.145 | 0.000423 | 353 | 564 | 78 | 37.508 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-lazy | ok | 12 | 343 | 0.217 | 0.000633 | 380 | 58 | 30 | 37.266 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | ok | 15 | 3375 | 5.466 | 0.001620 | 3388 | 1680 | 120 | 50.238 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | ok | 15 | 3375 | 6.581 | 0.001950 | 3459 | 225 | 57 | 49.711 |

## Concrete BBM models

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 328 | 282 | 38 | 2 | 6 | 0 | 4.865 | 0.659 | 13.9 | 0.560955 | 0.0 | 0.0 | 0 | 2498.5 |
| instantiated-lazy | 328 | 280 | 40 | 2 | 6 | 0 | 4.511 | 0.654 | 13.4 | 0.464659 | 0.0 | 0.0 | 0 | 2499.1 |

## Unknown-function BBM models (topology + fixed points)

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 328 | 180 | 148 | 0 | 0 | 0 | 2.870 | 0.249 | 226.3 | 0.012183 | 12061.5 | 764.4 | 7214 | 327.4 |
| instantiated-lazy | 328 | 173 | 155 | 0 | 0 | 0 | 3.256 | 0.441 | 194.1 | 0.024908 | 753.4 | 270.3 | 2472 | 114.5 |

## Non-timeout failures

| Task | Group | Status | Error |
|------|-------|--------|-------|
| bbm_243_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_243_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_252_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_252_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_253_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3170004 KiB > 3145728 KiB) |
| bbm_253_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3222056 KiB > 3145728 KiB) |
| bbm_302_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_302_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_303_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_303_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_304_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_304_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_305_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_305_concrete__instantiated-lazy | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_322_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3218024 KiB > 3145728 KiB) |
| bbm_322_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3236308 KiB > 3145728 KiB) |

## Slowest successful cases (top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_300_unknown | instantiated-lazy | 59.751 | 2168 | 0.027561 | 3000 | 3381 | 718 | 104.152 |
| bbm_132_concrete | instantiated-lazy | 59.043 | 44 | 1.341886 | 192 | 0 | 0 | 96.168 |
| bbm_283_concrete | instantiated-eager | 57.076 | 23 | 2.481587 | 173 | 0 | 0 | 279.387 |
| bbm_132_concrete | instantiated-eager | 55.056 | 44 | 1.251274 | 192 | 0 | 0 | 95.703 |
| bbm_017_unknown | instantiated-eager | 54.976 | 1661 | 0.033098 | 1711 | 77386 | 1540 | 113.691 |
| bbm_282_concrete | instantiated-eager | 54.326 | 53 | 1.025024 | 189 | 0 | 0 | 303.059 |
| bbm_246_concrete | instantiated-eager | 53.353 | 20 | 2.667660 | 188 | 0 | 0 | 94.652 |
| bbm_182_unknown | instantiated-eager | 52.639 | 1806 | 0.029147 | 1820 | 142480 | 1806 | 179.438 |
| bbm_078_concrete | instantiated-lazy | 51.786 | 14 | 3.698972 | 178 | 0 | 0 | 149.055 |
| bbm_210_concrete | instantiated-eager | 51.222 | 1 | 51.222249 | 145 | 0 | 0 | 105.055 |

## Highest time per trap space (successful, spaces > 0; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_210_concrete | instantiated-eager | 51.222 | 1 | 51.222249 | 145 | 0 | 0 | 105.055 |
| bbm_210_concrete | instantiated-lazy | 31.321 | 1 | 31.320852 | 145 | 0 | 0 | 104.609 |
| bbm_204_concrete | instantiated-eager | 6.906 | 1 | 6.906301 | 78 | 0 | 0 | 63.277 |
| bbm_161_concrete | instantiated-eager | 13.126 | 2 | 6.563206 | 98 | 0 | 0 | 59.512 |
| bbm_196_concrete | instantiated-lazy | 35.748 | 7 | 5.106918 | 68 | 0 | 0 | 81.652 |
| bbm_002_concrete | instantiated-eager | 51.106 | 11 | 4.645963 | 150 | 0 | 0 | 208.422 |
| bbm_204_concrete | instantiated-lazy | 4.507 | 1 | 4.506922 | 78 | 0 | 0 | 63.711 |
| bbm_161_concrete | instantiated-lazy | 8.577 | 2 | 4.288717 | 98 | 0 | 0 | 59.742 |
| bbm_041_concrete | instantiated-eager | 45.056 | 11 | 4.096035 | 142 | 0 | 0 | 115.195 |
| bbm_146_concrete | instantiated-lazy | 43.900 | 11 | 3.990877 | 61 | 0 | 0 | 2499.066 |

## Most reported trap spaces (successful; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_314_unknown | instantiated-eager | 24.654 | 5479 | 0.004500 | 5489 | 0 | 1242 | 76.934 |
| bbm_314_unknown | instantiated-lazy | 45.412 | 5479 | 0.008288 | 5815 | 0 | 678 | 77.262 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | 10.324 | 3969 | 0.002601 | 3982 | 11424 | 200 | 58.457 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | 18.845 | 3969 | 0.004748 | 4218 | 1239 | 138 | 55.625 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | 5.466 | 3375 | 0.001620 | 3388 | 1680 | 120 | 50.238 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | 6.581 | 3375 | 0.001950 | 3459 | 225 | 57 | 49.711 |
| bbm_297_unknown | instantiated-eager | 18.525 | 2556 | 0.007248 | 2585 | 0 | 642 | 54.629 |
| bbm_297_unknown | instantiated-lazy | 9.604 | 2556 | 0.003757 | 2743 | 0 | 464 | 54.836 |
| bbm_181_unknown | instantiated-eager | 33.390 | 2235 | 0.014940 | 2248 | 129484 | 1724 | 180.086 |
| bbm_300_unknown | instantiated-eager | 43.393 | 2168 | 0.020015 | 2279 | 46806 | 1808 | 142.281 |

## Short meta analysis

The tables above are generated directly from the run's `results.csv`. Concrete BBM models with explicit functions complete quickly and stay output-bound, while the uninterpreted-function variants generate instantiated trap-space and monotonicity lemmas. Time per trap space separates genuinely expensive runs from runs that are merely reporting many spaces; the per-level breakdown for each case is in the gitignored `<task_id>_levels.csv` files.
