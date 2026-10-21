# Fixed-point SAT-spec instances

Ready-to-run `.aeon` files (regulatory graph + `fix` / fixed-point annotations) from the SAT 2026 benchmark set. They are **not** stored in git; `run_benchmarks.py --prepare-only` downloads them from Seafile.

Integer / BMA instances are not part of this suite yet.

| Suite id | Directory | Zip | Notes |
|----------|-----------|-----|--------|
| `bbm` | `bbm-random-128-sat-spec/` | [bbm-random-128-sat-spec.zip](https://seafile.infra.sybila.fi.muni.cz/seafhttp/f/f4104efa7d914684b92d/) | Boolean, known SAT. Large unzip (~10 GB). |
| `omnipath` | `sampled_scc/` | [neural-diff-sampled-scc.zip](https://seafile.infra.sybila.fi.muni.cz/seafhttp/f/ef5b3c39e83248cfb916/) | Boolean, partial observations on a 308-gene SCC. |

URLs and default `--solver` lists live in `../experiments.toml`.
