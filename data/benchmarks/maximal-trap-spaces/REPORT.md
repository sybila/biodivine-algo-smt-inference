# Maximal trap space benchmark report

Generated from `results.csv` and `run_info.txt` by `bench_maximal_trap_spaces report`; this file records the last observed run of the internal benchmark harness (not run in CI). Raw results are gitignored under `results/`.

## Run configuration

- Tasks: 445 (ok 436, timeout 9, memory limit 0, error 0)
- Per-case limits: timeout 60 s, memory 3072 MiB, max solutions 100000, parallel 16

`ok` means the enumeration finished (possibly at the configured solution cap; see the `capped` column in the summary). `timeout` and `memory` were stopped by the per-case limits. `time per trap space` is wall time divided by the number of reported spaces and is blank/`-` when no spaces were reported.

## Synthetic results

| Case | Encoding | Status | Vars | Spaces | Time (s) | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|--------|-----:|-------:|---------:|---------------:|----------:|------------:|---------------:|--------------:|
| synthetic_concrete_or_hub_2x3 | instantiated-eager | ok | 8 | 9 | 0.013 | 0.001435 | 16 | 0 | 0 | 36.363 |
| synthetic_concrete_or_hub_2x3 | instantiated-lazy | ok | 8 | 9 | 0.017 | 0.001944 | 16 | 0 | 0 | 37.449 |
| synthetic_concrete_or_hub_2x3 | quantified-individual | ok | 8 | 9 | 0.012 | 0.001387 | 16 | 0 | 0 | 36.715 |
| synthetic_concrete_or_hub_2x3 | quantified-merge | ok | 8 | 9 | 0.013 | 0.001425 | 16 | 0 | 0 | 37.359 |
| synthetic_concrete_or_hub_3x3 | instantiated-eager | ok | 12 | 27 | 0.024 | 0.000901 | 37 | 0 | 0 | 37.496 |
| synthetic_concrete_or_hub_3x3 | instantiated-lazy | ok | 12 | 27 | 0.017 | 0.000629 | 37 | 0 | 0 | 37.621 |
| synthetic_concrete_or_hub_3x3 | quantified-individual | ok | 12 | 27 | 0.027 | 0.000982 | 37 | 0 | 0 | 36.988 |
| synthetic_concrete_or_hub_3x3 | quantified-merge | ok | 12 | 27 | 0.017 | 0.000620 | 37 | 0 | 0 | 37.938 |
| synthetic_concrete_or_hub_3x4 | instantiated-eager | ok | 15 | 64 | 0.027 | 0.000426 | 77 | 0 | 0 | 37.707 |
| synthetic_concrete_or_hub_3x4 | instantiated-lazy | ok | 15 | 64 | 0.042 | 0.000653 | 77 | 0 | 0 | 38.117 |
| synthetic_concrete_or_hub_4x4 | instantiated-eager | ok | 20 | 256 | 0.092 | 0.000361 | 273 | 0 | 0 | 38.410 |
| synthetic_concrete_or_hub_4x4 | instantiated-lazy | ok | 20 | 256 | 0.099 | 0.000387 | 273 | 0 | 0 | 39.266 |
| synthetic_identity_levels_n30 | instantiated-eager | ok | 30 | 60 | 0.029 | 0.000488 | 90 | 0 | 0 | 36.312 |
| synthetic_identity_levels_n30 | instantiated-lazy | ok | 30 | 60 | 0.040 | 0.000662 | 90 | 0 | 0 | 36.000 |
| synthetic_identity_levels_n50 | instantiated-eager | ok | 50 | 100 | 0.088 | 0.000881 | 150 | 0 | 0 | 36.727 |
| synthetic_identity_levels_n50 | instantiated-lazy | ok | 50 | 100 | 0.066 | 0.000659 | 150 | 0 | 0 | 36.672 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-eager | ok | 8 | 49 | 0.031 | 0.000636 | 56 | 376 | 52 | 36.609 |
| synthetic_uninterpreted_or_hub_2x3 | instantiated-lazy | ok | 8 | 49 | 0.035 | 0.000720 | 74 | 45 | 20 | 36.559 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-individual | ok | 8 | 49 | 0.036 | 0.000741 | 56 | 0 | 0 | 36.375 |
| synthetic_uninterpreted_or_hub_2x3 | quantified-merge | ok | 8 | 49 | 0.063 | 0.001279 | 56 | 0 | 0 | 37.660 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | ok | 14 | 3969 | 14.140 | 0.003563 | 3982 | 11424 | 200 | 58.836 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | ok | 14 | 3969 | 16.219 | 0.004086 | 4218 | 1239 | 138 | 55.297 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-eager | ok | 12 | 343 | 0.195 | 0.000569 | 353 | 564 | 78 | 37.711 |
| synthetic_uninterpreted_or_hub_3x3 | instantiated-lazy | ok | 12 | 343 | 0.211 | 0.000615 | 380 | 58 | 30 | 37.547 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | ok | 15 | 3375 | 6.201 | 0.001837 | 3388 | 1680 | 120 | 50.406 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | ok | 15 | 3375 | 7.326 | 0.002171 | 3459 | 225 | 57 | 50.027 |

## Concrete BBM models

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 181 | 180 | 1 | 0 | 0 | 0 | 0.839 | 0.282 | 11.2 | 0.105067 | 0.0 | 7.6 | 38 | 1254.1 |
| instantiated-lazy | 45 | 45 | 0 | 0 | 0 | 0 | 0.088 | 0.059 | 4.7 | 0.025761 | 0.0 | 2.8 | 12 | 40.3 |

## Unknown-function BBM models (topology + fixed points)

| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |
|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|
| instantiated-eager | 171 | 163 | 8 | 0 | 0 | 0 | 0.501 | 0.031 | 83.6 | 0.003926 | 2518.9 | 332.7 | 1724 | 179.4 |
| instantiated-lazy | 22 | 22 | 0 | 0 | 0 | 0 | 1.839 | 0.013 | 280.2 | 0.003430 | 125.9 | 79.9 | 678 | 76.3 |

## Non-timeout failures

No memory-limit or non-timeout errors in this run.

## Slowest successful cases (top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_314_unknown | instantiated-lazy | 38.454 | 5479 | 0.007018 | 5815 | 0 | 678 | 76.332 |
| bbm_314_unknown | instantiated-eager | 33.097 | 5479 | 0.006041 | 5489 | 0 | 1242 | 75.578 |
| bbm_159_concrete | instantiated-eager | 26.240 | 17 | 1.543505 | 56 | 0 | 16 | 1254.078 |
| bbm_181_unknown | instantiated-eager | 24.834 | 2235 | 0.011111 | 2248 | 129484 | 1724 | 179.383 |
| bbm_316_concrete | instantiated-eager | 22.552 | 27 | 0.835256 | 50 | 0 | 0 | 298.207 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | 16.219 | 3969 | 0.004086 | 4218 | 1239 | 138 | 55.297 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | 14.140 | 3969 | 0.003563 | 3982 | 11424 | 200 | 58.836 |
| bbm_315_concrete | instantiated-eager | 13.732 | 228 | 0.060229 | 273 | 0 | 0 | 147.977 |
| bbm_276_unknown | instantiated-eager | 7.855 | 1701 | 0.004618 | 1732 | 0 | 424 | 50.570 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | 7.326 | 3375 | 0.002171 | 3459 | 225 | 57 | 50.027 |

## Highest time per trap space (successful, spaces > 0; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_075_concrete | instantiated-eager | 4.761 | 2 | 2.380540 | 49 | 0 | 0 | 90.949 |
| bbm_159_concrete | instantiated-eager | 26.240 | 17 | 1.543505 | 56 | 0 | 16 | 1254.078 |
| bbm_287_concrete | instantiated-eager | 2.176 | 2 | 1.088154 | 52 | 0 | 2 | 40.238 |
| bbm_316_concrete | instantiated-eager | 22.552 | 27 | 0.835256 | 50 | 0 | 0 | 298.207 |
| bbm_203_concrete | instantiated-eager | 2.003 | 3 | 0.667764 | 43 | 0 | 2 | 42.805 |
| bbm_005_concrete | instantiated-eager | 0.539 | 1 | 0.539436 | 29 | 0 | 0 | 40.801 |
| bbm_325_concrete | instantiated-eager | 1.158 | 3 | 0.385935 | 52 | 0 | 0 | 40.145 |
| bbm_202_concrete | instantiated-eager | 0.770 | 2 | 0.385156 | 33 | 0 | 2 | 40.793 |
| bbm_065_concrete | instantiated-eager | 2.053 | 6 | 0.342144 | 38 | 0 | 4 | 42.605 |
| bbm_321_concrete | instantiated-eager | 1.654 | 5 | 0.330712 | 48 | 0 | 2 | 41.469 |

## Most reported trap spaces (successful; top 10)

| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |
|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|
| bbm_314_unknown | instantiated-eager | 33.097 | 5479 | 0.006041 | 5489 | 0 | 1242 | 75.578 |
| bbm_314_unknown | instantiated-lazy | 38.454 | 5479 | 0.007018 | 5815 | 0 | 678 | 76.332 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-eager | 14.140 | 3969 | 0.003563 | 3982 | 11424 | 200 | 58.836 |
| synthetic_uninterpreted_or_hub_2x6 | instantiated-lazy | 16.219 | 3969 | 0.004086 | 4218 | 1239 | 138 | 55.297 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-eager | 6.201 | 3375 | 0.001837 | 3388 | 1680 | 120 | 50.406 |
| synthetic_uninterpreted_or_hub_3x4 | instantiated-lazy | 7.326 | 3375 | 0.002171 | 3459 | 225 | 57 | 50.027 |
| bbm_181_unknown | instantiated-eager | 24.834 | 2235 | 0.011111 | 2248 | 129484 | 1724 | 179.383 |
| bbm_281_unknown | instantiated-eager | 2.845 | 1749 | 0.001627 | 1761 | 0 | 426 | 44.359 |
| bbm_276_unknown | instantiated-eager | 7.855 | 1701 | 0.004618 | 1732 | 0 | 424 | 50.570 |
| bbm_271_unknown | instantiated-eager | 2.821 | 502 | 0.005620 | 513 | 42954 | 1018 | 65.039 |

## Short meta analysis

The tables above are generated directly from the run's `results.csv`. Concrete BBM models with explicit functions complete quickly and stay output-bound, while the uninterpreted-function variants generate instantiated trap-space and monotonicity lemmas. Time per trap space separates genuinely expensive runs from runs that are merely reporting many spaces; the per-level breakdown for each case is in the gitignored `<task_id>_levels.csv` files.
