# Maximal trap space benchmark report

Generated from `results.csv` and `run_info.txt` by `bench_maximal_trap_spaces report`; this file records the last observed run of the internal benchmark harness (not run in CI). Raw results are gitignored under `results/`.

## Run configuration

- Tasks: 1338 (ok 1193, timeout 140, memory limit 4, error 1)
- Per-case limits: timeout 60 s, memory 3072 MiB, max solutions 100000, witness expansion cutoff 5, parallel 16

`ok` means the enumeration finished (possibly at the configured solution cap; see the `capped` column in the summary). `timeout` and `memory` were stopped by the per-case limits. `time per trap space` is wall time divided by the number of reported spaces and is blank/`-` when no spaces were reported.

## Synthetic results

| Case | Encoding | Status | Vars | Spaces | Time (s) | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|--------|-----:|-------:|---------:|---------------:|----------:|------------:|---------------:|--------------:|
| synthetic_concrete_or_hub_2x3 | instantiated-eager | ok | 8 | 9 | 0.013 | 0.001493 | 16 | 0 | 0 | 37.586 |
| synthetic_concrete_or_hub_2x3 | instantiated-lazy | ok | 8 | 9 | 0.013 | 0.001462 | 16 | 0 | 0 | 37.582 |
| synthetic_concrete_or_hub_2x3 | quantified-individual | ok | 8 | 9 | 0.018 | 0.001994 | 16 | 0 | 0 | 37.426 |
| synthetic_concrete_or_hub_2x3 | quantified-merge | ok | 8 | 9 | 0.018 | 0.002000 | 16 | 0 | 0 | 37.676 |
| synthetic_concrete_or_hub_3x3 | instantiated-eager | ok | 12 | 27 | 0.024 | 0.000904 | 37 | 0 | 0 | 37.773 |
| synthetic_concrete_or_hub_3x3 | instantiated-lazy | ok | 12 | 27 | 0.018 | 0.000660 | 37 | 0 | 0 | 37.910 |
| synthetic_concrete_or_hub_3x3 | quantified-individual | ok | 12 | 27 | 0.023 | 0.000862 | 37 | 0 | 0 | 37.863 |
| synthetic_concrete_or_hub_3x3 | quantified-merge | ok | 12 | 27 | 0.018 | 0.000680 | 37 | 0 | 0 | 37.820 |
| synthetic_concrete_or_hub_3x4 | instantiated-eager | ok | 15 | 64 | 0.035 | 0.000542 | 77 | 0 | 0 | 38.004 |
| synthetic_concrete_or_hub_3x4 | instantiated-lazy | ok | 15 | 64 | 0.035 | 0.000554 | 77 | 0 | 0 | 38.039 |
| synthetic_concrete_or_hub_4x4 | instantiated-eager | ok | 20 | 256 | 0.101 | 0.000393 | 273 | 0 | 0 | 39.336 |
| synthetic_concrete_or_hub_4x4 | instantiated-lazy | ok | 20 | 256 | 0.134 | 0.000524 | 273 | 0 | 0 | 38.680 |
| synthetic_identity_levels_n30 | instantiated-eager | ok | 30 | 60 | 0.031 | 0.000525 | 90 | 0 | 0 | 36.520 |
| synthetic_identity_levels_n30 | instantiated-lazy | ok | 30 | 60 | 0.040 | 0.000673 | 90 | 0 | 0 | 36.164 |
| synthetic_identity_levels_n50 | instantiated-eager | ok | 50 | 100 | 0.079 | 0.000795 | 150 | 0 | 0 | 37.023 |
| synthetic_identity_levels_n50 | instantiated-lazy | ok | 50 | 100 | 0.101 | 0.001011 | 150 | 0 | 0 | 36.730 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-eager | ok | 8 | 49 | 0.030 | 0.000614 | 56 | 376 | 52 | 36.332 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-lazy | ok | 8 | 49 | 0.030 | 0.000608 | 74 | 45 | 20 | 35.875 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-individual | ok | 8 | 49 | 0.036 | 0.000742 | 56 | 0 | 0 | 36.445 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-merge | ok | 8 | 49 | 0.077 | 0.001577 | 56 | 0 | 0 | 37.684 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | ok | 14 | 3969 | 9.794 | 0.002468 | 3982 | 11424 | 200 | 58.828 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | ok | 14 | 3969 | 16.810 | 0.004235 | 4218 | 1239 | 138 | 55.230 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-eager | ok | 12 | 343 | 0.149 | 0.000435 | 353 | 564 | 78 | 37.941 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-lazy | ok | 12 | 343 | 0.244 | 0.000712 | 380 | 58 | 30 | 37.305 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | ok | 15 | 3375 | 5.718 | 0.001694 | 3388 | 1680 | 120 | 50.141 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | ok | 15 | 3375 | 6.853 | 0.002030 | 3459 | 225 | 57 | 49.684 |

## Concrete BBM models

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 328 | 282 | 43 | 2 | 1 | 0 | 4.395 | 0.749 | 23.4 | 0.231958 | 0.0 | 19.4 | 266 | 1253.7 |
| instantiated-lazy | 328 | 281 | 45 | 2 | 0 | 0 | 4.891 | 0.864 | 22.2 | 0.426428 | 0.0 | 17.9 | 150 | 1253.4 |

## Unknown-function BBM models (topology + fixed points)

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 328 | 302 | 26 | 0 | 0 | 0 | 0.813 | 0.061 | 48.7 | 0.004286 | 7545.2 | 1695.4 | 55416 | 2195.6 |
| instantiated-lazy | 328 | 302 | 26 | 0 | 0 | 0 | 0.640 | 0.011 | 48.7 | 0.008998 | 56.7 | 21.7 | 787 | 247.1 |

## Non-timeout failures

| Task | Group | Status | Error |
|------|-------|--------|-------|
| bbm_253_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3237932 KiB > 3145728 KiB) |
| bbm_253_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3232744 KiB > 3145728 KiB) |
| bbm_304_concrete__instantiated-eager | bbm-concrete | error | Z3 returned UNKNOWN: (incomplete quantifiers) |
| bbm_322_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3212028 KiB > 3145728 KiB) |
| bbm_322_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3216448 KiB > 3145728 KiB) |

## Slowest successful cases (top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_240_concrete | instantiated-eager | 56.994 | 105 | 0.542805 | 354 | 0 | 104 | 157.539 |
| bbm_222_concrete | instantiated-lazy | 55.350 | 87 | 0.636208 | 351 | 0 | 78 | 157.730 |
| bbm_314_unknown | instantiated-lazy | 54.141 | 5479 | 0.009882 | 5813 | 0 | 678 | 75.641 |
| bbm_210_concrete | instantiated-lazy | 54.023 | 1 | 54.022745 | 145 | 0 | 0 | 104.609 |
| bbm_207_concrete | instantiated-lazy | 53.912 | 42 | 1.283608 | 171 | 0 | 36 | 278.211 |
| bbm_269_concrete | instantiated-eager | 53.142 | 97 | 0.547856 | 300 | 0 | 94 | 266.902 |
| bbm_181_unknown | instantiated-lazy | 52.810 | 2235 | 0.023629 | 3059 | 7305 | 787 | 72.340 |
| bbm_269_concrete | instantiated-lazy | 50.674 | 97 | 0.522413 | 374 | 0 | 94 | 262.883 |
| bbm_268_concrete | instantiated-lazy | 49.324 | 98 | 0.503307 | 376 | 0 | 94 | 263.852 |
| bbm_268_concrete | instantiated-eager | 48.289 | 98 | 0.492742 | 301 | 0 | 94 | 154.523 |

## Highest time per trap space (successful, spaces > 0; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_210_concrete | instantiated-lazy | 54.023 | 1 | 54.022745 | 145 | 0 | 0 | 104.609 |
| bbm_204_concrete | instantiated-eager | 16.631 | 2 | 8.315478 | 79 | 0 | 2 | 89.965 |
| bbm_145_concrete | instantiated-lazy | 8.435 | 2 | 4.217314 | 66 | 0 | 2 | 51.648 |
| bbm_161_concrete | instantiated-eager | 14.141 | 4 | 3.535156 | 100 | 0 | 4 | 87.992 |
| bbm_152_concrete | instantiated-lazy | 24.554 | 7 | 3.507754 | 66 | 0 | 6 | 608.398 |
| bbm_151_concrete | instantiated-eager | 24.189 | 7 | 3.455544 | 140 | 0 | 6 | 169.145 |
| bbm_152_concrete | instantiated-eager | 22.481 | 7 | 3.211627 | 60 | 0 | 6 | 607.453 |
| bbm_204_concrete | instantiated-lazy | 6.354 | 2 | 3.176959 | 81 | 0 | 2 | 62.504 |
| bbm_161_concrete | instantiated-lazy | 12.319 | 4 | 3.079636 | 104 | 0 | 4 | 87.156 |
| bbm_075_concrete | instantiated-lazy | 5.292 | 2 | 2.645868 | 49 | 0 | 0 | 90.527 |

## Most reported trap spaces (successful; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_314_unknown | instantiated-eager | 24.837 | 5479 | 0.004533 | 5489 | 0 | 1242 | 75.199 |
| bbm_314_unknown | instantiated-lazy | 54.141 | 5479 | 0.009882 | 5813 | 0 | 678 | 75.641 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | 9.794 | 3969 | 0.002468 | 3982 | 11424 | 200 | 58.828 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | 16.810 | 3969 | 0.004235 | 4218 | 1239 | 138 | 55.230 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | 5.718 | 3375 | 0.001694 | 3388 | 1680 | 120 | 50.141 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | 6.853 | 3375 | 0.002030 | 3459 | 225 | 57 | 49.684 |
| bbm_181_unknown | instantiated-eager | 24.051 | 2235 | 0.010761 | 2248 | 129484 | 1724 | 179.844 |
| bbm_181_unknown | instantiated-lazy | 52.810 | 2235 | 0.023629 | 3059 | 7305 | 787 | 72.340 |
| bbm_281_unknown | instantiated-eager | 2.554 | 1749 | 0.001460 | 1761 | 0 | 426 | 44.254 |
| bbm_281_unknown | instantiated-lazy | 3.547 | 1749 | 0.002028 | 1892 | 0 | 302 | 44.355 |

## Short meta analysis

The tables above are generated directly from the run's `results.csv`. Concrete BBM models with explicit functions complete quickly and stay output-bound, while the uninterpreted-function variants generate instantiated trap-space and monotonicity lemmas. Time per trap space separates genuinely expensive runs from runs that are merely reporting many spaces; the per-level breakdown for each case is in the gitignored `<task_id>_levels.csv` files.
