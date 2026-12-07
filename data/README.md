Various models and datasets for testing, benchmarking, and case studies. 

> Most sub-directories contain a more detailed readme files with additional information.

#### Current testing instances:
- `example_simple` - simple instances for testing various types of constraints and inference settings
- `example_weighted` - simple instances for testing weighted inference and priority classes
- `example_trap_space` - simple instances for testing inference with trap-space constraints

#### Benchmarks:
- `benchmarks` - simple harness for comparing SMT inference releases and variants. Benchmark sets are registered in `benchmarks/experiments.toml`; currently only `fixed-points` is present. Setup and runner commands are in `benchmarks/README.md`.

#### Case study data and older testing instances:
- `neural_differentiation` contains a large neural cell differentiation benchmark instance based on real-world scRNA-seq data.
- `myeloid` contains small model and fixed-point data from a simple inference case study on blood cell differentiation.
- `toy_models` contains a few very small toy examples used for initial testing of the fixed-point-based inference

 > For most models, the associated (usually fixed-point) data is provided as `.csv` files, such that the final inference 
 > inference problem specification was then generated using `convert-data-to-annotations.py`, which converts the `.csv` 
 > table into the `.aeon` annotation format that can be used by the inference solver. For every row, it declares a state,
 > requires it to be a fixed point, and fixes each variable of the state to its value. These are hard constraints,
 > or soft ones with `--weight W`. 
