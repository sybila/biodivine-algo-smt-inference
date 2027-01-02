# SMT inference of Boolean networks from uncertain data

This repository implements a prototype tool for inference of logic-based models (Boolean and Thomas networks) from biological observations. Internally, the tool uses SMT and uninterpreted functions to encode the properties of the desired model into a query processed by the Z3 solver. The project also provides standalone solvers that wrap the existing Z3 API and extend it with support for monotonic function arguments and bounded integers (see also the [architecture diagram](./ARCHITECTURE_DIAGRAM.png)).

### Inference solver binaries

The current new-stack binary is `solver_prototype`. It handles both exact and weighted problems via `--soft-constraint-strategy` (default `forbidden`) and exposes its operations as commands. The previous binaries `inference_problem_solver` (exact) and `inference_problem_solver_weighted` (optimize) still exist on the deprecated stack.

To build, make sure you have the Rust toolchain installed, then run `cargo build --release --bin solver_prototype`. The resulting binary should be located in `./target/release/`.
Alternatively, you can also directly run the solver using:
```
cargo run --release --bin solver_prototype -- [GLOBAL OPTIONS] COMMAND [COMMAND OPTIONS]
```

The available commands are:
- `infer` — infer a model and optionally enumerate solutions, with usage
  `solver_prototype [GLOBAL OPTIONS] infer [OPTIONS] <INPUT_PATH>`; its options are described below.
- `maximal-trap-spaces` — enumerate maximal trap spaces of a declared candidate space; see
   *Extremal trap space enumeration* below.
- `minimal-trap-spaces` — enumerate minimal trap spaces of a declared candidate space; see
   *Extremal trap space enumeration* below.

Run `solver_prototype --help` and `solver_prototype <COMMAND> --help` for the complete option
lists.

Global options are shared by all commands. They may be given before or after `COMMAND`:
- `--solver` — monotonicity strategy (see *Solver strategy* below);
- `--boolean-quantifier-optimization`, `--propagate-observations`, `--max-spec-expansion-arity`,
  `--bias-subspaces-to-any`, `--defer-lazy-consistency-lemmas`, and `--cnf-expansion-cutoff` —
  encoding and trap-space options (described below);
- `-v`/`--verbose` — logging verbosity.

The input `.aeon` model (with the constraint language described below) is the positional
`<INPUT_PATH>` argument of each command. The remaining options described in this section belong
to `infer`, except where noted.


**Reporting and solutions export (`infer`):** By default, `infer` prints `0`/`1` to indicate that the query is UNSAT/SAT. If the Z3 engine answers with `UNKNOWN`, it is reported as an error. If the model is Boolean, you can print it to a file using `--output-path` (when enumerating, each solution goes to its own numbered file, e.g., `out.aeon` -> `out.1.aeon`, `out.2.aeon`, …). For Boolean and multivalued models, you can also print the update rules directly using a proprietary format with `--print-update-rules`, and state valuations with `--print-state-valuations`. `--print-perturbations` prints the value of each perturbed variable and regulation (see *Perturbations* section below). The `.aeon` output and the printed update rules always describe the unperturbed network. 
Each reported solution starts with a `=== Solution #n ===` header (without enumeration, only if something is printed), followed by a `--- … ---` section per print option; update rules name their arguments after the regulators.

**Solver strategy (global):** Use `--solver` to choose a monotonicity strategy: `instantiated-eager` (default), `instantiated-lazy`, `quantified-individual`, or `quantified-merge`. If trap space constraints are present, they are enforced in the same way (eager or lazy instantiation, or quantified formulas).

**Soft constraints (`infer`):** Use `--soft-constraint-strategy` to choose how soft constraints are treated: `forbidden` (reject a problem that contains any soft constraint; default), `hard` (assert as hard), `ignored` (record but do not enforce), or `enforced` (optimize). 
`--print-soft-constraints` prints, per priority class, the penalty of every reported solution and the number of soft constraints it violates; under `enforced`, also the penalty bounds reported by Z3's optimization (when enumerating, each solution is optimal among those not yet enumerated, so its penalty can only grow). 

**CEGAR (`infer`):** `--cegar-max-cex-per-prop-per-round` and `--print-cegar-candidates` currently concern `all_fixed_points` properties (see *All fixed points* section below). 

**Intermediate optimize solutions (`infer`):** `--print-intermediate-results` prints incremental optimize models, each under a `=== Intermediate model #k (optimizing solution #n) ===` header (states, perturbations, and softs only; no update-rule decode or `.aeon` save). When enumerating, it applies to every solution, so the intermediate models are interleaved with the solutions.

**Trap space optimizations (global):** 
- `--bias-subspaces-to-any` (default `true`): a search heuristic that makes the solver prefer `*` for variables in trap spaces that are not directly specified. This can help reduce the number of added trap space lemmas (under instantiated strategies). It changes only which solution is found first, not which solutions exist (under `--soft-constraint-strategy enforced`, the bias is weaker).
- When solving problem involving trap space constraints with `instantiated-lazy` strategy, `--defer-lazy-consistency-lemmas` (default `true`) only adds the consistency lemmas between the trap spaces of an update function once its other trap-space lemmas hold. 
- When solving problem involving trap space constraints with `instantiated-eager` or `instantiated-lazy`, `--cnf-expansion-cutoff` (default `32`) asserts a consistency lemma whose CNF has at most this many clauses directly as that CNF, and a larger one as a single disjunction (`0`: always a single disjunction). 
- `--max-spec-expansion-arity` (default `16`) sets how many non-monotone arguments of a fully specified update function are expanded into a quantifier-free `2^k`-point specification; larger functions keep a quantified specification. 
- `--propagate-observations` (default `true`) and `--boolean-quantifier-optimization` (default `true`) enable exact-observation propagation and simple Boolean-quantifier elimination respectively, as in `infer`.

### Input format

Input for the inference process is an `.aeon` file, describing a partially specified Boolean network. Additional constraints for the inference solver are given as "annotations" within the `.aeon` file. The order of constraints in the file does not influence satisfiability, but it can influence computation time, since it also changes the order in which assertions are given to the solver.

**Soft constraints** For some constraints, we indicate that they can be augmented with `weight` (**positive** decimal; default is `1.0`) and `priority_class` (int; default is `0`) to indicate that they are *soft constraints*. The `solver_prototype` default `--soft-constraint-strategy=forbidden` rejects any problem that contains them. Under `enforced`, they do not have to be satisfied, but the solver will try to minimize the weight of violated soft constraints in each priority class, with priority classes being sorted in ascending order. `hard` treats them as required; `ignored` drops them. Some examples are given later in this tutorial. 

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

**State declarations** You can declare the existence of model states with specific properties that the inference engine will try to match. In general, you use `state_name/variable_name` to reference the value of a variable in a declared state. State names (like the names of spaces and perturbations) can only contain letters, numbers, and underscores.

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

The compared values need to be enclosed in backticks (i.e, \`). In general, all comparison constraints can be also given as soft constraints. A line must end with `:` after its right operand (or with its `weight` / `priority_class`); an incomplete line is an error. Comparisons can also be used to bind the variables of spaces (`#space/variable`, operators `in`, `equal`, and `not_equal`), see **Spaces and trap spaces** below.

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

**Legacy JSON fixed points** For backwards compatibility, a fixed point can also be given as one JSON object. `fix : <state> : <json>` declares the state, requires it to be a fixed point, and assigns the listed variables. These constraints are always hard (no `weight` or `priority_class`). Prefer the `state` annotations above in new files.

```
# This is the same as declaring 'stateA', asserting that it is a fixed point,
# and that 'varX = 1' and 'varY = 0'. The JSON object can also be written
# escaped, as #`{...}`#.

#! fix : stateA : {"varX": 1, "varY": 0}
```

**Spaces and trap spaces**
- A space is a hyper-cube of the state space. We only support spaces for *Boolean* models. 
- To constrain the space, we can specify what values are admissible for each variable in it: `0` (corresponding to bounds `[0, 0]`), `1` (corresponding to bounds `[1, 1]`), or `*` (both values belong to the space, corresponding to bounds `[0, 1]`). A space is never empty. 
- Space is a *trap space* of the network if every update function maps every state of the space back into the space (for each variable, every input in the space, projected to its regulators, gives an output allowed by the space). 

Spaces are declared like states, and the values of their variables are bound by comparisons with `#space/variable`:
 - `in` takes one space value or a non-empty set of them in braces, e.g. `` `{0, *}` ``;
 - `equal` takes one space value, `not_equal` one space value (the other two are allowed);
 - the variable in a space must be the left operand; `*` and sets need backticks;
 - several lines on one variable are separate constraints that must all hold;
 - they can be soft (`weight`, `priority_class`), like other comparisons.

`space : trap_space : <name> :` requires a space to be a trap space of the network, and `perturbed : <perturbation> : space : trap_space : <name> :` a trap space of the network perturbed by `<perturbation>` (see **Perturbations** below). A space can be a trap space under one perturbation and not in the unperturbed network, or not a trap space at all. Trap spaces are always hard constraints and only supported in Boolean models.

```
# 'ts1' is a trap space with x = 1, y = 0 or *; z is not bound, so the solver chooses it.
#! space : declare : ts1
#! comparison : equal : `#ts1/x` : 1 :
#! comparison : in : `#ts1/y` : `{0, *}` :
#! space : trap_space : ts1 :

# 'ts2' is a trap space with x = 0 or 1 of the network perturbed by 'ko'.
#! space : declare : ts2
#! comparison : not_equal : `#ts2/x` : `*` :
#! perturbed : ko : space : trap_space : ts2 :
```

A value that no constraint fixes is chosen by the solver, like an unconstrained state value; to require `*`, write it. `--print-state-valuations` prints each space as one line (`ts1: x = 1, y = *, z = 0`), instead of its two internal bound states (`ts1__low` and `ts1__high`), which constraints and projections cannot reference (just use `#ts1/x`). Examples are in `data/example_trap_space/` (`perturbed-trap.aeon` and `perturbed-trap-candidate.aeon` for perturbed networks).

**Space position relations** Two declared spaces can be related with `space : <relation> : <A> : <B> :`:

 - `subspace`: `A ⊆ B` (every state of `A` is also in `B`);
 - `proper_subspace`: `A ⊊ B` (`A ⊆ B`, but `A` and `B` are not equal; i.e. `B` has at least one more state);
 - `disjoint`: `A ∩ B = ∅` (the spaces have no state in common);
 - `intersects`: `A ∩ B ≠ ∅` (the spaces share at least one state, not necessarily a subspace relation);
 - `equal`: `A = B` (both spaces contain the same states).

The relations are always hard (no `weight` or `priority_class`), Boolean-only, and hold regardless of the chosen update functions. Several relations can be combined by repeating the annotation (they must all hold). They read no update function, so under `perturbed : <name>` the perturbation plays no role (a warning is shown with `--verbose=warn`). Example: `data/example_trap_space/position-constraints.aeon`.

```
# `M` is inside `target` and does not intersect `avoid`; `overlap` shares a state with `M`.
#! space : subspace : M : target :
#! space : disjoint : M : avoid :
#! space : intersects : M : overlap :
```

**Extremal trap space enumeration** The library functions `enumerate_extremal_trap_spaces(problem, "M", &options)` and `for_each_extremal_trap_space(problem, "M", &options, callback)` enumerate the trap spaces of a space declared in the inference problem (e.g. `space : declare : M`), reporting the inclusion-maximal or inclusion-minimal ones according to `ExtremalTrapSpacesOptions::extremum` (maximal by default). The wrappers `enumerate_maximal_trap_spaces` / `for_each_maximal_trap_space` and `enumerate_minimal_trap_spaces` / `for_each_minimal_trap_space` fix the extremum. They take the **name of the declared space**, not a concrete target: impose any constraints on `M` in the problem, for example the position relations `space : subspace : M : target :` and `space : disjoint : M : avoid :`, or binding comparisons on `#M/...`. The enumerator validates that the space exists, automatically adds `space : trap_space : M :` in the selected context (the wild type by default, or the concrete-fixed perturbation named in `ExtremalTrapSpacesOptions::perturbation`), and keeps all user constraints as ordinary hard constraints. With `C` the hard constraints of the problem, the result is the union over valid networks of the inclusion-maximal (resp. inclusion-minimal) elements of `{ T | T is a trap space of the network and T satisfies C }`: extremality is assessed among the constraint-satisfying trap spaces, so a constraint that excludes a larger (resp. smaller) trap space makes a smaller (resp. larger) one extremal. Problems with soft constraints and non-Boolean models are rejected. Examples: `data/example_trap_space/position-constraints.aeon` and the benchmark harness in `data/benchmarks/maximal-trap-spaces/`.

**Update functions on spaces** `$v/#space` is the update function of `v` on every state in a given space (projected to the regulators of `v`), as `$v/state` is the update function of `v` in single state. Compared with a constant, it requires one output on the whole cube: `equal` with `0` / `1`, or `not_equal` (the other output). The right side must be a constant, and the line is always hard (no `weight` or `priority_class` for now). Under `perturbed : <name>`, it constrains the update function of the perturbed network. If some variable is not specified in the space (not bound to `1`/`0`/`*`), the solver chooses what it evaluates to. Examples: `data/example_trap_space/update-function-on-space.aeon` and, with the cube below in a whole network, `update-function-on-space-larger.aeon`.

```
# f_v(1, *, *) = 0, for an update function f_v(x1, x2, x3).
#! space : declare : c
#! comparison : equal : `#c/x1` : 1 :
#! comparison : equal : `#c/x2` : `*` :
#! comparison : equal : `#c/x3` : `*` :
#! comparison : equal : `$v/#c` : 0 :
```

**Legacy JSON trap spaces** For backwards compatibility, `trap : <name> : <json>` declares a space, requires it to be a trap space of the unperturbed network, and binds the listed variables: either one value (`0`, `1`, `"0"`, `"1"`, `"*"`) or a non-empty list of them. It is not supported under `perturbed`. Prefer the native annotations above; `python3 data/convert-json-trap-spaces.py <model.aeon>` prints the model with its JSON trap spaces converted (example: `data/example_trap_space/legacy-json-trap.aeon`).

```
# The same 'ts1' as above.
#! trap : ts1 : {"x": 1, "y": [0, "*"]}
```

**Perturbations** A perturbation is a named system intervention that is applied to the constraints listed under `perturbed : <name>` (any constraint annotation except the deprecated `fix` and `trap`; regulation properties are not supported under perturbations). States and spaces are shared with the unperturbed network, so a perturbation only changes the update functions these constraints evaluate. A constraint that involves no update functions is the same as without `perturbed`; it is allowed, with a warning (shown with `--verbose=warn`). The perturbation can modify (one or more of) either:

 - the output of a variable's update function (`variable`), modelling an over-expression or a knockout;
 - one regulator inside the update function of one target (`regulation`), modelling the removal of a single interaction. Other readers of the regulator are unchanged.

A perturbed element's value is specified as either a constant in the domain of the variable (or of the regulator), or `?` to let the solver infer a suitable perturbed value. Using `?`, we essentially let the solver compute a control strategy. Perturbation elements are also marked as `must` or `may`. Entries under `must` are always applied (e.g., perturbations used for inference). Entries under `may` are candidates: the solver decides whether to apply them, so a perturbation describes a family of interventions (allowing us to operate over many control strategies). Smaller interventions are not preferred yet, but we can add relevant constraints later. Inferred values and candidate decisions are shared by all constraints of the perturbation.

```
#! perturbation : declare : ctrl                         # names, like states
#! perturbation : ctrl : must : variable : a : 0         # f_a is replaced by 0
#! perturbation : ctrl : must : variable : b : ?         # f_b is replaced by any value
#! perturbation : ctrl : may : variable : c : ?          # f_c may be replaced by any value 
#! perturbation : ctrl : must : regulation : d : e : 1   # inside f_e, d is replaced by 1
#! perturbation : ctrl : may : regulation : e : d : ?    # inside f_d, e may be replaced by any value

#! perturbed : ctrl : state : fixed_point : t :
```

The parser rejects unknown keys, values outside the domain, regulations that do not exist, and the same element under both `must` and `may`. `--print-perturbations` prints each value (`a = 0`, `a -> b = 1`, or `unperturbed` for a candidate that is not applied). Examples are in `data/example_simple/perturbation-{sat,unsat,inferred,inferred-weighted,candidate,regulation}.aeon`.

**All fixed points** `state : fixed_point` asks for one fixed point. An `all_fixed_points` property instead constrains every fixed point of the network: each fixed point that satisfies all `when` comparisons must satisfy all `then` comparisons (`when` is optional; at least one `then` is required). The name only groups the comparisons. Operands are constants, `X` (the value of `X` in the fixed point), or `$X` (its update, equal to `X` at a fixed point); states (`s/X`) are not allowed. Under `perturbed : <name>`, the property applies to the fixed points of the perturbed network.

```
# Every fixed point with `a = 1` has `b = 1`.
#! all_fixed_points : a_on : when : equal : `a` : `1` :
#! all_fixed_points : a_on : then : equal : `b` : `1` :

#! perturbed : ctrl : all_fixed_points : no_b : then : equal : `b` : `0` :
```

These properties are enforced by CEGAR: each candidate network is checked for fixed points that violate a property, and each such counterexample is excluded by a lemma ("this state is not a fixed point") before solving again. 
`--cegar-max-cex-per-prop-per-round` (default 100) limits the counterexamples per property and round; with `-v`, each round's new counterexamples are logged. 
`--print-cegar-candidates` prints every rejected CEGAR candidate.
Examples are in `data/example_simple/all-fixed-points-{sat,unsat,perturbed-sat,perturbed-inferred}.aeon` (the last one with unknown update functions and a knockout).

A property becomes soft with a property-level `weight` and/or `priority_class` (defaults: weight 1, class 0; the weight must be positive). Each violating fixed point then costs the weight in that class, so the optimum minimizes the (weighted) number of violating fixed points; each lemma above becomes a soft constraint. A fixed point that violates several properties (of the same perturbation) gets a single lemma: hard if one of them is hard, otherwise one soft constraint per class whose weight is the sum of their weights. Example: `data/example_simple/all-fixed-points-soft.aeon`.

```
#! all_fixed_points : a_on : then : equal : `a` : `1` :
#! all_fixed_points : a_on : weight : 3
```

- Weights on individual `then` comparisons are not supported, and `when` cannot have weights.
- With any soft constraint in the problem (ordinary or a soft property), `all_fixed_points` properties are rejected under `--soft-constraint-strategy=ignored` for now.
- `%soft` is rejected with soft CEGAR-based properties: its soft constraints are the individual violating fixed points, so it would enumerate sets of fixed points, not of properties. `--optimal-only` works with them: it stops at the first solution that costs more than the first one, including the cost of violating fixed points found only later.

### Enumeration of solutions

> WARNING: Enumeration of multiple solutions is not supported by the deprecated weighted solver
> (`inference_problem_solver_weighted`). `solver_prototype` supports it (see "Soft constraints and optimization").

**Output.** By default, the solver reports `0`/`1` to indicate that the problem is UNSAT/SAT. The deprecated binaries
can also report `?` if the solving process is interrupted; `solver_prototype` treats Z3 `UNKNOWN` as an error. If you
specify some `--print-*` argument, the respective part of the solution is printed as well (assuming a solution exists).

**Multiple solutions.** Use `--solutions=X` to set an upper limit on the number of solutions (at least 1). Use one or
more `--projection=X` arguments to require that the enumerated solutions are unique only with respect to some part of
the specification. The solver still prints everything that was requested, but only enforces uniqueness for the
projected items:

| Projection                           | Items that must differ                     |
|--------------------------------------|--------------------------------------------|
| `state/var`                          | a specific variable in a state             |
| `state/*`                            | all variables in a state                   |
| `*/var`                              | a specific variable across all states      |
| `*/*`                                | all state data                             |
| `#space/var`                         | a specific variable in a space (its value `0`, `1`, or `*`) |
| `#space/*`                           | all variables in a space                   |
| `#*/var`                             | a specific variable across all spaces      |
| `#*/*`                               | all spaces                                 |
| `$var`                               | a specific update function                 |
| `$*`                                 | all update functions                       |
| `@perturbation/var`                  | a perturbed variable in a perturbation     |
| `@perturbation/regulator->target`    | a perturbed regulation in a perturbation   |
| `@perturbation/*`                    | everything perturbed by a perturbation     |
| `@*/*`                               | everything perturbed by all perturbations  |
| `%soft`                              | the set of violated soft constraints (only with `--soft-constraint-strategy=enforced`, see below) |

`solver_prototype` projects onto `*/*`, `#*/*`, `$*`, and `@*/*` by default. Don't forget to escape `$` and `#` when
running from `bash`.

**Spaces.** The bound states of a space are not ordinary states: `*/*` and `*/var` skip them, and `state/*` or
`state/var` cannot name them. Spaces are projected with the `#` items instead, which block the space value (`0`, `1`, or `*`)
of each projected variable. Without them, solutions that differ only in their spaces are reported once, *including
networks that differ only in the update function values those spaces force*.

**Unconstrained values.** A state variable, an inferred perturbation value, or a candidate that no constraint uses is
unconstrained: it is printed as `0` (or `unperturbed`), and projecting onto it enumerates all its values. For example,
`*/*` lists every value of a declared state that no constraint mentions. The same holds for a variable in a space that
no constraint fixes: it can be `0`, `1`, or `*`, so `#*/*` (in the default projection) reports one solution per value,
possibly with the same network.

**Soft constraints and optimization.** With `--soft-constraint-strategy=enforced`, every solution is the cheapest
remaining one, so solutions are enumerated in the order of increasing penalty (shown per solution with
`--print-soft-constraints`). Projecting onto `%soft` (only allowed with `enforced`) blocks the soft constraints that
a solution violates: every later solution must satisfy at least one soft constraint that it violated. This enumerates
the solutions whose sets of satisfied soft constraints are maximal, cheapest first (a solution that violates nothing
ends the enumeration). Combined with other projected items, a later solution either differs in those items,
or satisfies one of the violated soft constraints. 
With `--optimal-only` (also only with `enforced`), the enumeration
only reports optimal solutions, i.e., those with the same penalty in every priority class as the initial one, and stops
afterwards (e.g., `--optimal-only --projection='$*'` lists the update functions of optimal models). Note that every enumerated
solution usually requires a full optimization run, so enumerating many solutions under `enforced` soft constraints can be slow; a limit,
`--optimal-only`, or `%soft` keeps it manageable.

**Perturbations.** Projecting onto a perturbed variable or regulation enumerates its inferred value and, for a
candidate, whether it is perturbed. The value of an unperturbed candidate and a declared constant value are never
enumerated.

**Update functions.** The solver does not enumerate individual functions, but *classes* of functions that the
inference problem cannot tell apart: they agree at all *points* (argument values) the problem uses. Each class is
reported using one representative function. In the future, we want to provide a more rigorous way to print the whole
class, not just one function from it. Each combination of update functions is reported at most once, but several
combinations can be "merged" into one reported solution, so the solver may not enumerate every individual solution.

For example, if the inference problem does not use function `f(x, y)` at all, the solver reports only one class
(represented by `f(x, y) = false`), because it is irrelevant which `f` is chosen. Similarly, if the problem only
requires `f(1,1) = 1`, the solver only reports `f(x,y) = x & y`, because all the other functions that satisfy the
specification agree with `x & y` at `(1,1)`. Multiple classes are reported when the problem allows different values
at the points it uses: if it enforces `f(1,1) = 1` OR `f(0,0) = 1`, there are three classes, represented by `x & y`,
`!x & !y`, and `(x & y) | (!x & !y)`.

The points of each function are taken from every occurrence in the constraints, so `$*` can list solutions that differ
only at such points. `--fn-point-blocking-strategy` selects which points are blocked:

| Strategy            | Blocked points                                                        | Result                                                                                  |
|---------------------|-----------------------------------------------------------------------|-----------------------------------------------------------------------------------------|
| `all` (default)     | every point that appears in any solver assertion, including the points introduced by earlier blocks | finest classes (sometimes close to individual functions), the most solutions, growing blocking clauses |
| `exclude-blocks`    | like `all`, except the points introduced by blocks                     | in between                                                                              |
| `first-pre-check`   | only the points known before the first solution                       | coarsest classes, the fewest solutions                                                  |

Unless new function applications are added during the enumeration (e.g., by a lazy solver extension),
`exclude-blocks` and `first-pre-check` block the same points and report the same solutions.

### Extremal trap space enumeration

The `maximal-trap-spaces` and `minimal-trap-spaces` commands enumerate the [maximal trap spaces]
(resp. inclusion-minimal trap spaces) of the networks satisfying the inference problem, for a
candidate space declared in the model:

```
solver_prototype [GLOBAL OPTIONS] maximal-trap-spaces --space <NAME> [OPTIONS] <INPUT_PATH>
solver_prototype [GLOBAL OPTIONS] minimal-trap-spaces --space <NAME> [OPTIONS] <INPUT_PATH>
```

Both commands share the same options and the same underlying enumerator (minimal enumeration is
the dual of maximal: levels are walked from most fixed variables downwards and superspaces of
found trap spaces are blocked instead of subspaces). The `.aeon` model declares the candidate
space (e.g. `space : declare : M`) and any position constraints on it
(`space : subspace : M : target :`, `space : proper_subspace : M : top :`,
`space : disjoint : M : avoid :`, …; see *Space position relations* above) or variable bindings.
The enumerator adds the trap-space requirement for the selected space in the evaluated network
context and reports the inclusion-maximal (resp. inclusion-minimal) spaces that satisfy all hard
constraints of the problem. A space `T` is reported if some valid network has `T` as a
constraint-satisfying trap space and no strict superspace `U` (resp. strict subspace `U`) of `T`
is also a constraint-satisfying trap space of that same network. Each distinct space is reported
once, and the result is the union over all valid networks. Order is unspecified.

**Scope.** Extremal trap space enumeration supports Boolean models with hard constraints only.
Problems with any soft constraint (including a soft `all_fixed_points` property) and non-Boolean
models are rejected with an error. By default the wild type is evaluated even when the inference
problem contains perturbations; `--perturbation <NAME>` selects a concrete fixed perturbation as
the evaluated network context (all entries must be applied unconditionally with fixed constants;
candidate `may` entries and inferred `?` values are rejected for now).

**Options.** All global solver and encoding options above apply. Command options (identical for
both commands):

- `--space NAME` (required): name of the candidate space declared in the input model. A missing or
  undeclared space is rejected with a clear error.
- `--solutions N` (at least 1, unlimited by default) limits the number of reported spaces.
- `--perturbation NAME`: evaluate trap spaces in the network under the named concrete fixed
  perturbation declared in the model.
- `--witness-expansion-cutoff N` (default `5`): for the `¬TrapSpace(X)` blocker, expand boxes with
  at most this many non-monotonic `*` regulators into explicit input points instead of using a
  fresh witness constant.
- `--output-format text|json` (default `text`). `text` prints one line per space as
  `space: var = value, ...` listing every model variable (`0`, `1`, or `*`). `json` prints one
  JSON array of objects mapping each variable name to `"0"`, `"1"`, or `"*"`.

For example, `data/example_trap_space/maximal-trap-spaces.aeon` is a minimal 3-variable fully
specified network where `a` and `b` form a toggle and `c` copies `a`; it declares the candidate
space `M` as a proper subspace of the universal space and disjoint from an `avoid` space:

```
cargo run --release --bin solver_prototype -- maximal-trap-spaces \
    data/example_trap_space/maximal-trap-spaces.aeon --space M
space: a = 0, b = 0, c = *
space: a = 1, b = 1, c = *

cargo run --release --bin solver_prototype -- maximal-trap-spaces \
    data/example_trap_space/maximal-trap-spaces.aeon --space M --output-format json
[{"a":"0","b":"0","c":"*"},{"a":"1","b":"1","c":"*"}]
```

In `data/example_trap_space/minimal-trap-spaces.aeon`, every update function flips its input,
so there is no fixed point and no singleton trap space. The minimal trap spaces leave `c`
free (fixing it would destroy trapness), while the only maximal trap space is the universal
space:

```
cargo run --release --bin solver_prototype -- minimal-trap-spaces \
    data/example_trap_space/minimal-trap-spaces.aeon --space M
space: a = 1, b = 0, c = *
space: a = 0, b = 1, c = *
```

The order of the reported spaces is unspecified. Missing/undeclared candidate spaces,
unsupported combinations (soft constraints, abstract/inferred perturbations, non-Boolean models)
and inapplicable command options exit with a non-zero status and a clear error on stderr.
Comments on the `.aeon` model are also shown in `data/example_trap_space/readme.md`.

[maximal trap spaces]: https://link.springer.com/article/10.1007/s00285-020-01513-7
