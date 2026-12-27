# Maximal trap space benchmark report

Generated from `results.csv` and `run_info.txt` by `bench_maximal_trap_spaces report`; this file records the last observed run of the internal benchmark harness (not run in CI). Raw results are gitignored under `results/`.

## Run configuration

- Tasks: 730 (ok 672, timeout 55, memory limit 2, error 1)
- Per-case limits: timeout 60 s, memory 3072 MiB, max solutions 100000, parallel 16

`ok` means the enumeration finished (possibly at the configured solution cap; see the `capped` column in the summary). `timeout` and `memory` were stopped by the per-case limits. `time per trap space` is wall time divided by the number of reported spaces and is blank/`-` when no spaces were reported.

## Synthetic results

| Case | Encoding | Status | Vars | Spaces | Time (s) | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|--------|-----:|-------:|---------:|---------------:|----------:|------------:|---------------:|--------------:|
| synthetic_concrete_or_hub_2x3 | instantiated-eager | ok | 8 | 9 | 0.012 | 0.001336 | 16 | 0 | 0 | 36.879 |
| synthetic_concrete_or_hub_2x3 | instantiated-lazy | ok | 8 | 9 | 0.012 | 0.001355 | 16 | 0 | 0 | 37.336 |
| synthetic_concrete_or_hub_2x3 | quantified-individual | ok | 8 | 9 | 0.016 | 0.001745 | 16 | 0 | 0 | 37.168 |
| synthetic_concrete_or_hub_2x3 | quantified-merge | ok | 8 | 9 | 0.012 | 0.001350 | 16 | 0 | 0 | 36.949 |
| synthetic_concrete_or_hub_3x3 | instantiated-eager | ok | 12 | 27 | 0.026 | 0.000973 | 37 | 0 | 0 | 37.293 |
| synthetic_concrete_or_hub_3x3 | instantiated-lazy | ok | 12 | 27 | 0.021 | 0.000773 | 37 | 0 | 0 | 37.742 |
| synthetic_concrete_or_hub_3x3 | quantified-individual | ok | 12 | 27 | 0.021 | 0.000777 | 37 | 0 | 0 | 37.832 |
| synthetic_concrete_or_hub_3x3 | quantified-merge | ok | 12 | 27 | 0.020 | 0.000754 | 37 | 0 | 0 | 37.652 |
| synthetic_concrete_or_hub_3x4 | instantiated-eager | ok | 15 | 64 | 0.035 | 0.000540 | 77 | 0 | 0 | 37.508 |
| synthetic_concrete_or_hub_3x4 | instantiated-lazy | ok | 15 | 64 | 0.045 | 0.000705 | 77 | 0 | 0 | 37.648 |
| synthetic_concrete_or_hub_4x4 | instantiated-eager | ok | 20 | 256 | 0.131 | 0.000510 | 273 | 0 | 0 | 38.660 |
| synthetic_concrete_or_hub_4x4 | instantiated-lazy | ok | 20 | 256 | 0.146 | 0.000570 | 273 | 0 | 0 | 38.566 |
| synthetic_identity_levels_n30 | instantiated-eager | ok | 30 | 60 | 0.047 | 0.000779 | 90 | 0 | 0 | 36.445 |
| synthetic_identity_levels_n30 | instantiated-lazy | ok | 30 | 60 | 0.047 | 0.000783 | 90 | 0 | 0 | 36.539 |
| synthetic_identity_levels_n50 | instantiated-eager | ok | 50 | 100 | 0.101 | 0.001012 | 150 | 0 | 0 | 36.301 |
| synthetic_identity_levels_n50 | instantiated-lazy | ok | 50 | 100 | 0.079 | 0.000788 | 150 | 0 | 0 | 36.965 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-eager | ok | 8 | 49 | 0.032 | 0.000662 | 56 | 376 | 52 | 36.195 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-lazy | ok | 8 | 49 | 0.034 | 0.000701 | 74 | 45 | 20 | 36.594 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-individual | ok | 8 | 49 | 0.058 | 0.001190 | 56 | 0 | 0 | 37.145 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-merge | ok | 8 | 49 | 0.080 | 0.001642 | 56 | 0 | 0 | 37.781 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | ok | 14 | 3969 | 15.047 | 0.003791 | 3982 | 11424 | 200 | 58.867 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | ok | 14 | 3969 | 17.331 | 0.004366 | 4218 | 1239 | 138 | 55.191 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-eager | ok | 12 | 343 | 0.180 | 0.000524 | 353 | 564 | 78 | 37.680 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-lazy | ok | 12 | 343 | 0.300 | 0.000875 | 380 | 58 | 30 | 37.754 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | ok | 15 | 3375 | 8.514 | 0.002523 | 3388 | 1680 | 120 | 50.445 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | ok | 15 | 3375 | 7.476 | 0.002215 | 3459 | 225 | 57 | 49.117 |

## Concrete BBM models

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 328 | 281 | 44 | 2 | 1 | 0 | 4.124 | 0.799 | 22.7 | 0.232178 | 0.0 | 18.6 | 266 | 1254.1 |
| instantiated-lazy | 45 | 45 | 0 | 0 | 0 | 0 | 0.093 | 0.068 | 4.7 | 0.027641 | 0.0 | 2.8 | 12 | 40.2 |

## Unknown-function BBM models (topology + fixed points)

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 309 | 298 | 11 | 0 | 0 | 0 | 0.953 | 0.060 | 48.0 | 0.005024 | 7626.2 | 1713.1 | 55416 | 2195.9 |
| instantiated-lazy | 22 | 22 | 0 | 0 | 0 | 0 | 2.625 | 0.019 | 280.6 | 0.004324 | 122.1 | 80.3 | 678 | 75.7 |

## Non-timeout failures

| Task | Group | Status | Error |
|------|-------|--------|-------|
| bbm_253_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3225668 KiB > 3145728 KiB) |
| bbm_304_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_322_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3157444 KiB > 3145728 KiB) |

## Slowest successful cases (top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_314_unknown | instantiated-lazy | 55.164 | 5479 | 0.010068 | 5813 | 0 | 678 | 75.707 |
| bbm_246_concrete | instantiated-eager | 45.187 | 40 | 1.129683 | 208 | 0 | 40 | 64.270 |
| bbm_181_unknown | instantiated-eager | 44.351 | 2235 | 0.019844 | 2248 | 129484 | 1724 | 179.672 |
| bbm_268_concrete | instantiated-eager | 41.142 | 98 | 0.419820 | 301 | 0 | 94 | 154.277 |
| bbm_253_unknown | instantiated-eager | 41.122 | 0 | - | 298 | 271824 | 12690 | 2195.941 |
| bbm_132_concrete | instantiated-eager | 39.713 | 63 | 0.630370 | 211 | 0 | 38 | 160.645 |
| bbm_207_concrete | instantiated-eager | 39.160 | 42 | 0.932371 | 145 | 0 | 36 | 277.000 |
| bbm_002_concrete | instantiated-eager | 38.751 | 20 | 1.937548 | 159 | 0 | 18 | 267.273 |
| bbm_113_concrete | instantiated-eager | 35.528 | 159 | 0.223446 | 341 | 0 | 150 | 94.402 |
| bbm_151_concrete | instantiated-eager | 35.035 | 7 | 5.005003 | 140 | 0 | 6 | 168.727 |

## Highest time per trap space (successful, spaces > 0; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_204_concrete | instantiated-eager | 10.395 | 2 | 5.197699 | 79 | 0 | 2 | 89.816 |
| bbm_151_concrete | instantiated-eager | 35.035 | 7 | 5.005003 | 140 | 0 | 6 | 168.727 |
| bbm_152_concrete | instantiated-eager | 22.414 | 7 | 3.201949 | 60 | 0 | 6 | 607.871 |
| bbm_161_concrete | instantiated-eager | 12.102 | 4 | 3.025424 | 100 | 0 | 4 | 87.785 |
| bbm_075_concrete | instantiated-eager | 4.492 | 2 | 2.246212 | 49 | 0 | 0 | 91.164 |
| bbm_145_concrete | instantiated-eager | 3.985 | 2 | 1.992254 | 64 | 0 | 2 | 48.090 |
| bbm_002_concrete | instantiated-eager | 38.751 | 20 | 1.937548 | 159 | 0 | 18 | 267.273 |
| bbm_159_concrete | instantiated-eager | 27.647 | 17 | 1.626312 | 56 | 0 | 16 | 1254.059 |
| bbm_209_concrete | instantiated-eager | 19.636 | 13 | 1.510442 | 100 | 0 | 4 | 154.391 |
| bbm_083_concrete | instantiated-eager | 29.620 | 22 | 1.346384 | 155 | 0 | 22 | 160.531 |

## Most reported trap spaces (successful; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_314_unknown | instantiated-eager | 32.294 | 5479 | 0.005894 | 5489 | 0 | 1242 | 76.105 |
| bbm_314_unknown | instantiated-lazy | 55.164 | 5479 | 0.010068 | 5813 | 0 | 678 | 75.707 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | 15.047 | 3969 | 0.003791 | 3982 | 11424 | 200 | 58.867 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | 17.331 | 3969 | 0.004366 | 4218 | 1239 | 138 | 55.191 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | 8.514 | 3375 | 0.002523 | 3388 | 1680 | 120 | 50.445 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | 7.476 | 3375 | 0.002215 | 3459 | 225 | 57 | 49.117 |
| bbm_181_unknown | instantiated-eager | 44.351 | 2235 | 0.019844 | 2248 | 129484 | 1724 | 179.672 |
| bbm_281_unknown | instantiated-eager | 2.801 | 1749 | 0.001602 | 1761 | 0 | 426 | 44.664 |
| bbm_276_unknown | instantiated-eager | 4.821 | 1701 | 0.002834 | 1732 | 0 | 424 | 50.410 |
| bbm_145_unknown | instantiated-eager | 9.717 | 751 | 0.012939 | 813 | 2932 | 646 | 52.602 |

## Short meta analysis

The tables above are generated directly from the run's `results.csv`. Concrete BBM models with explicit functions complete quickly and stay output-bound, while the uninterpreted-function variants generate instantiated trap-space and monotonicity lemmas. Time per trap space separates genuinely expensive runs from runs that are merely reporting many spaces; the per-level breakdown for each case is in the gitignored `<task_id>_levels.csv` files.
