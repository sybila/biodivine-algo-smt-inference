# Maximal trap space benchmark report

Generated from `results.csv` and `run_info.txt` by `bench_maximal_trap_spaces report`; this file records the last observed run of the internal benchmark harness (not run in CI). Selected result tables (`results.csv`, `summary.csv`, `run_info.txt`) are committed under `results/<run>/`; per-case JSON, logs and level CSVs are gitignored.

## Run configuration

- Tasks: 1386 (ok 1030, timeout 328, memory limit 28, error 0)
- Per-case limits: timeout 60 s, memory 3072 MiB, max solutions 100000, witness expansion cutoff 5, parallel 16

`ok` means the enumeration finished (possibly at the configured solution cap; see the `capped` column in the summary). `timeout` and `memory` were stopped by the per-case limits. `time per trap space` is wall time divided by the number of reported spaces and is blank/`-` when no spaces were reported.

## Synthetic results

| Case | Encoding | Status | Vars | Spaces | Time (s) | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|--------|-----:|-------:|---------:|---------------:|----------:|------------:|---------------:|--------------:|
| synthetic_concrete_or_hub_2x3 | instantiated-eager | ok | 8 | 9 | 0.013 | 0.001396 | 16 | 0 | 0 | 37.652 |
| synthetic_concrete_or_hub_2x3 | instantiated-lazy | ok | 8 | 9 | 0.016 | 0.001809 | 16 | 0 | 0 | 36.996 |
| synthetic_concrete_or_hub_2x3 | quantified-individual | ok | 8 | 9 | 0.017 | 0.001879 | 16 | 0 | 0 | 36.973 |
| synthetic_concrete_or_hub_2x3 | quantified-merge | ok | 8 | 9 | 0.012 | 0.001313 | 16 | 0 | 0 | 37.184 |
| synthetic_concrete_or_hub_3x3 | instantiated-eager | ok | 12 | 27 | 0.018 | 0.000648 | 37 | 0 | 0 | 37.680 |
| synthetic_concrete_or_hub_3x3 | instantiated-lazy | ok | 12 | 27 | 0.018 | 0.000674 | 37 | 0 | 0 | 37.629 |
| synthetic_concrete_or_hub_3x3 | quantified-individual | ok | 12 | 27 | 0.016 | 0.000588 | 37 | 0 | 0 | 37.652 |
| synthetic_concrete_or_hub_3x3 | quantified-merge | ok | 12 | 27 | 0.022 | 0.000830 | 37 | 0 | 0 | 37.664 |
| synthetic_concrete_or_hub_3x4 | instantiated-eager | ok | 15 | 64 | 0.029 | 0.000454 | 77 | 0 | 0 | 38.016 |
| synthetic_concrete_or_hub_3x4 | instantiated-lazy | ok | 15 | 64 | 0.039 | 0.000616 | 77 | 0 | 0 | 37.492 |
| synthetic_concrete_or_hub_4x4 | instantiated-eager | ok | 20 | 256 | 0.093 | 0.000361 | 273 | 0 | 0 | 38.684 |
| synthetic_concrete_or_hub_4x4 | instantiated-lazy | ok | 20 | 256 | 0.102 | 0.000397 | 273 | 0 | 0 | 39.082 |
| synthetic_identity_levels_n30 | instantiated-eager | ok | 30 | 60 | 0.036 | 0.000598 | 90 | 0 | 0 | 36.195 |
| synthetic_identity_levels_n30 | instantiated-lazy | ok | 30 | 60 | 0.039 | 0.000650 | 90 | 0 | 0 | 36.547 |
| synthetic_identity_levels_n50 | instantiated-eager | ok | 50 | 100 | 0.093 | 0.000927 | 150 | 0 | 0 | 36.734 |
| synthetic_identity_levels_n50 | instantiated-lazy | ok | 50 | 100 | 0.079 | 0.000785 | 150 | 0 | 0 | 36.699 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-eager | ok | 8 | 49 | 0.032 | 0.000655 | 56 | 376 | 52 | 36.594 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-lazy | ok | 8 | 49 | 0.034 | 0.000686 | 74 | 45 | 20 | 36.301 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-individual | ok | 8 | 49 | 0.045 | 0.000928 | 56 | 0 | 0 | 37.082 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-merge | ok | 8 | 49 | 0.063 | 0.001290 | 56 | 0 | 0 | 37.277 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | ok | 14 | 3969 | 9.828 | 0.002476 | 3982 | 11424 | 200 | 58.480 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | ok | 14 | 3969 | 21.324 | 0.005373 | 4218 | 1239 | 138 | 55.254 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-eager | ok | 12 | 343 | 0.143 | 0.000418 | 353 | 564 | 78 | 37.719 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-lazy | ok | 12 | 343 | 0.212 | 0.000619 | 380 | 58 | 30 | 37.695 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | ok | 15 | 3375 | 5.356 | 0.001587 | 3388 | 1680 | 120 | 50.590 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | ok | 15 | 3375 | 8.685 | 0.002573 | 3459 | 225 | 57 | 49.488 |

## Concrete BBM models

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 340 | 319 | 7 | 14 | 0 | 0 | 0.874 | 0.072 | 18.4 | 0.047298 | 0.0 | 0.0 | 0 | 1642.2 |
| instantiated-lazy | 340 | 320 | 6 | 14 | 0 | 0 | 1.167 | 0.076 | 18.5 | 0.054654 | 0.0 | 0.0 | 0 | 1642.2 |

## Unknown-function BBM models (topology + fixed points)

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 340 | 186 | 154 | 0 | 0 | 0 | 2.260 | 0.259 | 227.9 | 0.011942 | 10916.0 | 761.1 | 7214 | 327.7 |
| instantiated-lazy | 340 | 179 | 161 | 0 | 0 | 0 | 2.719 | 0.462 | 178.2 | 0.025736 | 737.1 | 274.0 | 2480 | 108.1 |

## Non-timeout failures

| Task | Group | Status | Error |
|------|-------|--------|-------|
| bbm_079_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3263260 KiB > 3145728 KiB) |
| bbm_079_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3170420 KiB > 3145728 KiB) |
| bbm_146_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3187612 KiB > 3145728 KiB) |
| bbm_146_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3248028 KiB > 3145728 KiB) |
| bbm_152_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3192944 KiB > 3145728 KiB) |
| bbm_152_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3172624 KiB > 3145728 KiB) |
| bbm_252_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3210560 KiB > 3145728 KiB) |
| bbm_252_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3155088 KiB > 3145728 KiB) |
| bbm_253_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3215632 KiB > 3145728 KiB) |
| bbm_253_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3255956 KiB > 3145728 KiB) |
| bbm_254_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3222340 KiB > 3145728 KiB) |
| bbm_254_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3193312 KiB > 3145728 KiB) |
| bbm_255_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3235500 KiB > 3145728 KiB) |
| bbm_255_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3151592 KiB > 3145728 KiB) |
| bbm_261_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3234932 KiB > 3145728 KiB) |
| bbm_261_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3172368 KiB > 3145728 KiB) |
| bbm_263_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3167640 KiB > 3145728 KiB) |
| bbm_263_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3177204 KiB > 3145728 KiB) |
| bbm_285_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3178708 KiB > 3145728 KiB) |
| bbm_285_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3237204 KiB > 3145728 KiB) |
| bbm_305_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3240584 KiB > 3145728 KiB) |
| bbm_305_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3256984 KiB > 3145728 KiB) |
| bbm_306_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3261196 KiB > 3145728 KiB) |
| bbm_306_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3241256 KiB > 3145728 KiB) |
| bbm_307_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3228908 KiB > 3145728 KiB) |
| bbm_307_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3228080 KiB > 3145728 KiB) |
| bbm_322_concrete__instantiated-eager | bbm-concrete | memory | memory limit exceeded (3184680 KiB > 3145728 KiB) |
| bbm_322_concrete__instantiated-lazy | bbm-concrete | memory | memory limit exceeded (3230768 KiB > 3145728 KiB) |

## Slowest successful cases (top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_258_concrete | instantiated-lazy | 52.016 | 37 | 1.405842 | 249 | 0 | 0 | 1073.918 |
| bbm_017_unknown | instantiated-eager | 49.776 | 1747 | 0.028492 | 1797 | 78362 | 1546 | 114.809 |
| bbm_182_unknown | instantiated-lazy | 44.607 | 1806 | 0.024699 | 2721 | 6929 | 720 | 72.426 |
| bbm_316_concrete | instantiated-eager | 41.030 | 27 | 1.519636 | 50 | 0 | 0 | 651.418 |
| bbm_316_concrete | instantiated-lazy | 40.568 | 27 | 1.502503 | 50 | 0 | 0 | 651.473 |
| bbm_143_unknown | instantiated-eager | 39.772 | 1759 | 0.022610 | 1856 | 26522 | 2050 | 102.508 |
| bbm_303_unknown | instantiated-eager | 32.831 | 154 | 0.213191 | 1661 | 0 | 7208 | 104.895 |
| bbm_280_concrete | instantiated-lazy | 29.004 | 19 | 1.526527 | 195 | 0 | 0 | 303.812 |
| bbm_144_unknown | instantiated-lazy | 28.080 | 345 | 0.081391 | 1571 | 0 | 2480 | 108.051 |
| bbm_276_unknown | instantiated-lazy | 27.286 | 1701 | 0.016041 | 1794 | 0 | 166 | 50.414 |

## Highest time per trap space (successful, spaces > 0; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_280_concrete | instantiated-lazy | 29.004 | 19 | 1.526527 | 195 | 0 | 0 | 303.812 |
| bbm_316_concrete | instantiated-eager | 41.030 | 27 | 1.519636 | 50 | 0 | 0 | 651.418 |
| bbm_316_concrete | instantiated-lazy | 40.568 | 27 | 1.502503 | 50 | 0 | 0 | 651.473 |
| bbm_151_concrete | instantiated-eager | 5.928 | 4 | 1.482121 | 137 | 0 | 0 | 868.039 |
| bbm_258_concrete | instantiated-lazy | 52.016 | 37 | 1.405842 | 249 | 0 | 0 | 1073.918 |
| bbm_151_concrete | instantiated-lazy | 5.488 | 4 | 1.371912 | 137 | 0 | 0 | 868.184 |
| bbm_211_concrete | instantiated-eager | 3.866 | 4 | 0.966599 | 187 | 0 | 0 | 109.910 |
| bbm_280_concrete | instantiated-eager | 16.520 | 19 | 0.869490 | 195 | 0 | 0 | 304.215 |
| bbm_159_concrete | instantiated-lazy | 7.209 | 9 | 0.800952 | 48 | 0 | 0 | 845.305 |
| bbm_277_concrete | instantiated-eager | 11.222 | 16 | 0.701376 | 181 | 0 | 0 | 463.730 |

## Most reported trap spaces (successful; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_314_unknown | instantiated-eager | 22.167 | 5479 | 0.004046 | 5489 | 0 | 1242 | 75.367 |
| bbm_340_unknown | instantiated-eager | 13.187 | 5043 | 0.002615 | 5054 | 0 | 558 | 58.625 |
| bbm_340_unknown | instantiated-lazy | 17.957 | 5043 | 0.003561 | 5172 | 0 | 315 | 56.992 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | 9.828 | 3969 | 0.002476 | 3982 | 11424 | 200 | 58.480 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | 21.324 | 3969 | 0.005373 | 4218 | 1239 | 138 | 55.254 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | 5.356 | 3375 | 0.001587 | 3388 | 1680 | 120 | 50.590 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | 8.685 | 3375 | 0.002573 | 3459 | 225 | 57 | 49.488 |
| bbm_297_unknown | instantiated-eager | 17.302 | 2556 | 0.006769 | 2585 | 0 | 642 | 54.488 |
| bbm_297_unknown | instantiated-lazy | 15.592 | 2556 | 0.006100 | 2743 | 0 | 464 | 54.672 |
| bbm_182_unknown | instantiated-eager | 22.147 | 1806 | 0.012263 | 1820 | 142480 | 1806 | 181.160 |

## Short meta analysis

The tables above are generated directly from the run's `results.csv`. Concrete BBM models with explicit functions complete quickly and stay output-bound, while the uninterpreted-function variants generate instantiated trap-space and monotonicity lemmas. Time per trap space separates genuinely expensive runs from runs that are merely reporting many spaces; the per-level breakdown for each case is in the gitignored `<task_id>_levels.csv` files.
