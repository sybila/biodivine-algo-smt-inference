# Trap-space instances

Ready-to-run `.aeon` files (regulatory graph + `trap` trap-space annotations, legacy JSON syntax) from the AAAI 2027 benchmark set. In all of them, a trap-space value that the specification does not fix can be any of `0`, `1`, `*` (`["0", "1", "*"]`, the `-any` in the names), the format of AEON and this tool. They are **not** stored in git; `run_benchmarks.py --prepare-only` downloads them from Seafile.

| Suite id | Directory | Zip | Notes |
|----------|-----------|-----|-------|
| `bbm` | `bbm-random-16-trap-spec-any/` | [bbm-random-16-trap-spec-any.zip](https://seafile.infra.sybila.fi.muni.cz/seafhttp/f/1844e34b6b994549b3b9/) | Boolean BBM models with trap-space specifications (see *Generation*), 4482 instances. Large download (~1.5 GB zip, ~14 GB unpacked). |
| `bbm-limited` | `bbm-random-16-trap-spec-any-limited/` | [bbm-random-16-trap-spec-any-limited.zip](https://seafile.infra.sybila.fi.muni.cz/seafhttp/f/6ac763508002497695c4/) | A subset of `bbm` (424 instances), from the smallest 20% of the source models. |
| `omnipath` | `sampled_scc_traps_any/` | [omnipath-trap-benchmarks.zip](https://seafile.infra.sybila.fi.muni.cz/seafhttp/f/fdcc16cd6ecc4b399480/) | Boolean, the networks of the fixed-point `omnipath` suite with trap spaces (144 instances). The zip also contains `sampled_scc_traps/`, the same instances in the format of Bonesis, where an unspecified value is `"*"`; this tool reads `"*"` as the value `*`, so the harness keeps only `sampled_scc_traps_any/`. |

URLs and default `--solver` lists live in `../experiments.toml`.

## Generation

- **BBM:** models from [Biodivine Boolean Models](https://github.com/sybila/biodivine-boolean-models)
  with their inputs fixed to random constants (16 samples, the `random-16`). The specification is
  the model's essential trap spaces, all of them or a random sample of 16, 32, 64, ... (one
  instance per size, until all fit); the last number in a file name is that size. Only the
  regulatory graph is kept, so the original model is a solution.
- **Omnipath:** a 308-gene strongly connected part of a literature GRN from OmniPath, with one
  trap space per binarized scRNA-seq phenotype profile (Di Bella et al., Nature 2021). All
  profiles together are not satisfiable, so the observations are sub-sampled at retention levels
  from 10% to 90% (16 random seeds per level).
