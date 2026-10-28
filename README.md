# SMT inference of Boolean networks from uncertain data

This repository implements a prototype tool for inference of logic-based models (Boolean and Thomas networks) from biological observations. Internally, the tool uses SMT and uninterpreted functions to encode the properties of the desired model into a query processed by the Z3 solver. The project also provides standalone solvers that wrap the existing Z3 API and extend it with support for monotonic function arguments and bounded integers (see also the [architecture diagram](./ARCHITECTURE_DIAGRAM.png)).

### Inference solver binaries

The current new-stack binary is `solver_prototype`. It handles both exact and weighted problems via `--soft-constraint-strategy` (default `forbidden`). The previous binaries `inference_problem_solver` (exact) and `inference_problem_solver_weighted` (optimize) still exist on the deprecated stack.

To build, make sure you have the Rust toolchain installed, then run `cargo build --release --bin solver_prototype`. The resulting binary should be located in `./target/release/`.

Alternatively, you can also directly run the solver using:
```
cargo run --release --bin solver_prototype -- [OPTIONS] <INPUT_PATH>
```

And the soon-to-be-deprecated binaries with:
```
cargo run --release --bin inference_problem_solver -- [OPTIONS] <INPUT_PATH>
cargo run --release --bin inference_problem_solver_weighted -- [OPTIONS] <INPUT_PATH>
```

Use `--help` to list the available options. The input file is an `.aeon` model file containing desired regulations of the influence graph, with the constraint language described below.

By default, `solver_prototype` prints `0`/`1` to indicate that the query is UNSAT/SAT. Z3 `UNKNOWN` is reported as an error rather than `?`. If the model is Boolean, you can print it to a file using `--output-path`. For Boolean and multivalued models, you can also print the update rules directly using a proprietary format with `--print-update-rules`, and state valuations with `--print-state-valuations`. `--print-perturbations` prints the value of each perturbed variable and regulation (see **Perturbations** below). The `.aeon` output and the printed update rules always describe the unperturbed network.

Use `--solver` to choose a monotonicity strategy: `instantiated-eager` (default), `instantiated-lazy`, `quantified-individual`, or `quantified-merge`. 
Use `--soft-constraint-strategy` to choose how soft constraints are treated: `forbidden` (reject a problem that contains any soft constraint; default), `hard` (assert as hard), `ignored` (record but do not enforce), or `enforced` (optimize). Under `enforced`, the solver prints Optimize penalty bounds per priority class. 
`--print-soft-constraints` prints a per-class violation summary. 
`--print-intermediate-results` prints incremental optimize models (states, perturbations, and softs only; no update-rule decode or `.aeon` save).

The deprecated binaries use `--solver` for the same monotonicity encodings and can print `?` for UNKNOWN. The deprecated weighted binary is single-solution only.

### Input format

Input for the inference process is an `.aeon` file, describing a partially specified Boolean network. Additional constraints for the inference solver are given as "annotations" within the `.aeon` file. The order of constraints in the file does not influence satisfiability, but it can influence computation time, since it also changes the order in which assertions are given to the solver.

**Soft constraints** For some constraints, we indicate that they can be augmented with `weight` (decimal; default is `1.0`) and `priority_class` (int; default is `0`) to indicate that they are *soft constraints*. The `solver_prototype` default `--soft-constraint-strategy=forbidden` rejects any problem that contains them. Under `enforced`, they do not have to be satisfied, but the solver will try to minimize the weight of violated soft constraints in each priority class, with priority classes being sorted in ascending order. `hard` treats them as required; `ignored` drops them. Some examples are given later in this tutorial. 

**Regulation constraints** The influence graph within the `.aeon` file directly encodes the regulation properties, which are interpreted according to the following mapping:

```
a -> b # essential, monotone (activation)
a -| b # essential, anti-monotone (inhibition)
a -? b # essential, no monotonicity constraint
a ->? b # monotone (activation), no essentiality constraint
a -|? b # anti-monotonce (inhibition), no essentiality constraint
a -?? b # no constraints
```

**Partially specified update functions** In the `.aeon` file, you can partially define selected update functions of the model using uninterpreted function symbols. *This feature is currently not supported by the inference solver. However, soon you should be able to specify concrete update functions for variables where they are fully known. Support for general uninterpreted expressions is then coming later.*

**Variable domains** By default, all variables are Boolean. If you wish to define certain variable as multivalued, use the following annotation:

```
# Domain of variable with name "v93" is [0,1,2].

#! variable : v93 : max_value : 2
```

Note that multivalued models currently cannot be written out as `.aeon` models using `--output-path`. However, you can use `--print-update-rules` to show the resulting update functions.

**State declarations** You can declare the existence of model states with specific properties that the inference engine will try to match. In general, you use `state_name/variable_name` to reference the value of a variable in a declared state. State names must start with a letter and can only contain letters, numbers, and underscores.

```
# All states that are referenced somewhere 
# in the file have to be declared. Duplicate 
# declarations are not allowed.

#! state : declare : stateA
#! state : declare : stateB
```

**Comparison constraints** As suggested by the name, comparison constraints compare two values using one of `equal`, `not_equal`, `less`, `less_equal`, `greater`, and `greater_equal`. The compared values must have the same "type" and can be:

 - The value of a variable in a state, e.g., `stateA/variableX`;
 - The output of an update function evaluated in a state, e.g. `$variableX/stateA`.
 - An `int` constant (with `1` interpreted as `true`, and `0` as `false`).

The compared values need to be enclosed in backticks (i.e, \`). In general, all comparison constraints can be also given as soft constraints.

```
# Assert that 'stateA/varX >= stateB/varX'. The trailing `:` 
# indicates that the constraint has no weight or priority class.

#! comparison : greater_equal : `stateA/varX` : `stateB/varX` :

# Assert that 'stateA/varX' is equal to update function of 'varX'
# evaluated in 'stateB'.

#! comparison : equal : `stateA/varX` : `$varX/stateB` :
```

**General state constraints** | It is possible to express many properties using combinations of comparisons as described above. However, for convenience, we also provide the following general state constraints, which are effectively just conjunctions of comparisons involving different states and update functions. An advantage of this formulation is that these combined constraints can have their weight and/or priority class assigned as a whole.

```
# Assert that 'stateA == stateB' with weight '1.2', 
# and 'stateA != stateB' with weight '0.8', 
# both in the default priority class '0'.

#! state : equal : stateA : stateB : weight : 1.2
#! state : not_equal : stateA : stateB : weight : 0.8

# Soft constraints with default weight '1' in priority class '2'
# that assert 'stateA' and 'stateB' are a fixed-points.

#! state : fixed_point : stateA : priority_class : 2
#! state : fixed_point : stateB : priority_class : 2
```

Note that for the whole states, the only supported comparisons are `equal` and `not-equal`, as there are multiple partial orders that we could consider to implement the remaining comparisons.

**Perturbations** A perturbation is a named assignment of values to variables (an over-expression or a knockout). While a constraint is asserted under that name, the update function of each listed variable is replaced by its value. A value is either a specified constant, which must lie in the variable's domain, or `?`, which lets the solver infer it. An inferred value is chosen once per perturbation and ranges over the variable's domain, so all constraints under that perturbation see the same value. Symbolic states are shared with the unperturbed network, so a perturbation changes only constraints that evaluate update functions (fixed points, and comparisons that use `$variable/state` for a perturbed variable). A comparison of two state values is unchanged. Regulation constraints under a perturbation are currently not allowed.

Names are declared with `perturbation : declare`. A declaration with no assignments is valid. Declaring the same name twice is an error, as is an unknown variable or a value that is neither a number nor `?`.

**Candidates** A variable listed under `perturbation : candidate` instead of `perturbation : declare` is a candidate: the solver decides whether the perturbation fixes it to its value. An unperturbed candidate keeps its update function. The value syntax is the same (`?` or a number). A perturbation with candidates thus describes a family of interventions: its declared variables are always perturbed, and any subset of its candidates is perturbed on top. The decision is shared by all constraints under that perturbation. A candidate needs its perturbation to be declared with `perturbation : declare : <name>`, and a variable cannot be both declared and a candidate of the same perturbation. *Smaller interventions are not preferred yet, so perturbing more candidates than necessary is a valid solution.*

**Regulation perturbations** A regulation perturbation replaces one regulator by a value inside the update function of one target, which models removing or forcing a single interaction (for example, an edge knockout). Under the perturbation, `f_b(a, …)` is evaluated as `f_b(v, …)`, while other variables regulated by `a`, and the states themselves, are unchanged. Regulations are listed as `regulator : target : value` under `perturbation : regulation` (always perturbed) or `perturbation : regulation_candidate` (the solver decides), with the same value syntax as variables, checked against the regulator's domain. The regulation must exist in the network. A regulation perturbation of a target that the same perturbation always perturbs has no effect and is rejected; a candidate target is allowed. The wild-type regulation constraints (monotonicity, essentiality) still apply to the unchanged update function.

`solver_prototype --print-perturbations` prints the value of each listed variable and regulation (as `a -> b = 0`) in every perturbation, and `unperturbed` for a candidate that the solution does not perturb. Known limitation: an inferred value that no constraint uses has no effect on the solution. An example is a perturbation without constraints that evaluate the perturbed variable's update function. Its printed value is arbitrary and can lie outside the variable's domain, and projecting onto it enumerates every choice. The same applies to a declared state that no constraint uses.

Under `perturbed / <name>`, the solver reads state comparisons, fixed points, and value comparisons. Those accept `weight` and `priority_class` in the same way as the unperturbed forms. Full examples are `data/example_simple/perturbation-sat.aeon` and `data/example_simple/perturbation-unsat.aeon`.

```
# Over-express `a` to 1, and knock out `a` and `b`.

#! perturbation : declare : p1
#! perturbation : declare : p1 : a : 1

#! perturbation : declare : p2
#! perturbation : declare : p2 : a : 0
#! perturbation : declare : p2 : b : 0

# After p1, fix1 is a fixed point. After p2, fix2 is a fixed point.
# This forces fix1[a]=1 and fix2[a]=fix2[b]=0.

#! perturbed : p1 : state : fixed_point : fix1 :
#! perturbed : p2 : state : fixed_point : fix2 :
```

```
# Network `a -> b`, `b -| a`: a negative loop without a fixed point.
# Find the value to fix `a` to so that `t` becomes a fixed point with `b` active.
# The solver infers `a = 1`. See `data/example_simple/perturbation-inferred.aeon`
# and its weighted variant `perturbation-inferred-weighted.aeon`.

#! perturbation : declare : ctrl
#! perturbation : declare : ctrl : a : ?

#! perturbed : ctrl : state : fixed_point : t :
#! comparison : equal : `t/b` : 1 :
```

```
# Network `a -> b`, `c -> b`, `b -| a`, where the input `c` is inactive in the wild type.
# Find the interventions on the candidates `a` (any value) and `c` (over-expression)
# that make `t` a fixed point with `b` active. The solver finds four, for example
# `a = 1, c = unperturbed`. See `data/example_simple/perturbation-candidate.aeon`.

#! perturbation : declare : ctrl
#! perturbation : candidate : ctrl : a : ?
#! perturbation : candidate : ctrl : c : 1

#! perturbed : ctrl : state : fixed_point : t :
#! comparison : equal : `t/b` : 1 :
#! comparison : equal : `$c/t` : 0 :
```

```
# Network `a -> b`, `b -| a`: a negative loop without a fixed point.
# Find the interactions to perturb (inside the target's update function) so that `t`
# becomes a fixed point with `b` active. The solver finds four, for example
# `a -> b = 1, b -> a = unperturbed`. See `data/example_simple/perturbation-regulation.aeon`.

#! perturbation : declare : ctrl
#! perturbation : regulation_candidate : ctrl : a : b : ?
#! perturbation : regulation_candidate : ctrl : b : a : ?

#! perturbed : ctrl : state : fixed_point : t :
#! comparison : equal : `t/b` : 1 :
```

### Enumeration of solutions

> WARNING: Enumeration of multiple solutions in the weighted solver variant is not 
supported, but is technically feasible
> and will be coming in later versions. 
By default, the solver will report `0`/`1` to indicate that the problem is UNSAT/SAT. The deprecated
binaries can also report `?` if the solving process is interrupted; `solver_prototype` treats Z3
`UNKNOWN` as an error. If you specify some `--print-*` argument, the respective part of the solution will
be also printed (assuming the solution exists).

If you want to enumerate more than one solution, use `--solutions=X` to indicate an upper limit. You can then
use one or more `--projection=X` arguments to indicate that you only want the enumerated solutions to be unique
with respect to some subset of the specification (specific variable in a state = `state/var`, all variables in
a state = `state/*`, specific variable across all states = `*/var`, all state data = `*/*`, specific update function
 = `$var`, all update functions = `$*`, perturbed variable in a perturbation = `@perturbation/var`,
perturbed regulation in a perturbation = `@perturbation/regulator->target`, everything perturbed by a perturbation
= `@perturbation/*`, everything perturbed by all perturbations = `@*/*`; don't forget to escape `$`
if running from `bash`). `solver_prototype` projects onto `*/*`, `$*`, and `@*/*` by default. Projecting onto a perturbed
variable or regulation enumerates its inferred value and, for a candidate, whether it is perturbed. The value of an
unperturbed candidate and a declared constant value are never enumerated. Function points are taken from every
occurrence in the constraints, including the unused branch of a perturbed candidate, so `$*` can list solutions that
differ only at such points.
The solver will
still print everything that was requested, but only enforce uniqueness for the items indicated by `--projection`.

**Important note on function enumeration:** Currently, the solver does not enumerate specific functions, but rather
"classes of partial function specifications", such that all functions in a class are indistinguishable by the provided
inference problem. Due to some technical limitations, the class is simply reported using one representative function.
In the future, we want to provide a more rigorous way to print the whole class, not just one function from it.

As an example, consider an inference problem that does not use function `f(x, y)` at all. Then, the solver will only
report one "class of functions" (represented by `f(x, y) = false`), because from the point of view of the inference
problem, it is irrelevant which `f` is chosen. Similarly, if the inference problem only requires that `f(1,1) = 1`,
the solver will only report `f(x,y) = x & y` because all the other functions that satisfy the specification agree
with `x & y` on the value of `f(1,1)`. In other words, multiple function classes are typically only reported when
there are multiple different "sets of points" that the inference problem can enforce about `f`. For example, if
the inference problem enforces `f(1,1) = 1` OR `f(0,0) = 1`, then there would be two function classes, one represented
using `x & y` and the other represented by `!x & !y`.