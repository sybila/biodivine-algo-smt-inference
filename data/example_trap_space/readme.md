There are the following test models, all in the native syntax (`#! space : declare`, space comparisons such as `` `#ts1/b` : `{0, *}` ``, and `#! space : trap_space`) except `legacy-json-trap.aeon`:

Simplest parsing and "won't panic" tests:
- `simple-trap.aeon`
    - Minimal 3-variable PSBN with no monotonicity/essentiality, one trap space with single-valued variable specification.
- `two-trap-monotone.aeon`
    - 3-variable PSBN with both monotonicity and essentiality, two trap spaces with more complex variable specification.
- `legacy-json-trap.aeon`
    - `two-trap-monotone.aeon` in the legacy JSON syntax (`#! trap : <name> : {json}`); `data/convert-json-trap-spaces.py` converts it to `two-trap-monotone.aeon`.

Satisfiable:
- `fully-spec-fp.aeon`
    - Simple 3-variable fully specified BN with two fixed points as trap spaces.
- `fully-spec-3v-trap-hierarchy.aeon`
    - Simple 3-variable fully specified BN with a trap space hierarchy (6 trap spaces).
- `3v-trap-hierarchy.aeon`
    - Simple 3-variable PSBN with a trap space hierarchy (6 trap spaces) forcing one sat solution.
- `fully-spec-4v-trap-hierarchy.aeon`
    - Simple 4-variable fully specified BN with an essential trap space hierarchy (6 trap spaces).
- `4v-trap-hierarchy.aeon`
    - Simple 4-variable PSBN with an essential trap space hierarchy (6 trap spaces).
- `fully-spec-constraint-combination.aeon`
    - Simple 3-variable PSBN with a trap space specification and additional fixed-point constraints declared using value comparisons.
- `perturbed-trap.aeon`
    - 3-variable PSBN with trap spaces of perturbed networks (a knockout, a fixed regulation, and an inferred value) and of the wild type.
- `perturbed-trap-candidate.aeon`
    - 2-variable PSBN with trap spaces under candidate (`may`) perturbations: a regulation perturbation and a knockout that must be selected, and a regulation perturbation and an over-expression that must not be.

- `update-function-on-space.aeon`
    - 2-variable trivial PSBN where update functions on spaces (`$v/#c` compared with a constant) force `f_v = a`.
- `update-function-on-space-larger.aeon`
    - 4-variable PSBN with a ternary function `f_v`, specified by its output on three spaces, e.g. `f_v(1, *, *) = 0` (the example in the main README). This forces `v = !x1 & x2 & x3`.
- `position-constraints.aeon`
    - 2-variable PSBN with declared spaces related by `subspace`, `proper_subspace`, `disjoint`, `intersects`, and `equal` position constraints, combined with bindings and a trap space.

Unsatisfiable:
- `fully-spec-fp-unsat.aeon`
    - Simple 3-variable fully specified BN with two fixed points as trap spaces that are not compatible with the functions.
- `fully-spec-unsat.aeon`
    - Simple fully specified BN with a trap space that is not compatible with the functions.
- `monotone-unsat.aeon`
    - 3-variable PSBN with both monotonicity and essentiality and two trap spaces that are together not compatible with the regulation properties.
- `monotone-unsat2.aeon`
    - Same as `monotone-unsat.aeon` but with slightly more complex trap space specification (multiple values possible for one of the variables).
- `conflicting-traps-unsat.aeon`
    - 3-variable PSBN with two trap spaces that are directly conflicting (when projected on regulators of variable c, the spaces intersect, but output value for c is different).
- `conflicting-traps-mono-unsat.aeon`
    - 3-variable PSBN with two trap spaces that are conflicting when accounting for monotonicity - when projected on regulators of variable c, one space is "greater" than the other (in terms of monotonicity), but its value for c is "smaller" than the other.
- `perturbed-trap-unsat.aeon`
    - 2-variable PSBN with a trap space of a perturbed network (a fixed regulation) that is not compatible with the regulation properties.

Maximal and minimal trap space enumeration (the `maximal-trap-spaces` and
`minimal-trap-spaces` commands):
- `maximal-trap-spaces.aeon`
    - Minimal 3-variable fully specified network (`a` and `b` toggle, `c` copies `a`). It declares the candidate space `M` as a proper subspace of the universal space and disjoint from an `avoid` space. Its maximal trap spaces are `a = 0, b = 0, c = *` and `a = 1, b = 1, c = *`; use `--space M`.
- `minimal-trap-spaces.aeon`
    - Fully specified network where every update function flips its input (`f_a = !b`, `f_b = !a`, `f_c = !c`), so there is no fixed point. Its minimal trap spaces are `a = 1, b = 0, c = *` and `a = 0, b = 1, c = *` — not single states, since fixing `c` destroys trapness; its only maximal trap space is the universal space. Use `--space M` with `minimal-trap-spaces`.
- `soft-constraint.aeon`
    - A model with a declared candidate space `M` and a soft fixed-point constraint, used to check that maximal trap space enumeration rejects soft constraints with a clear error.
- `non-boolean.aeon`
    - A one-variable model with an integer domain and a declared candidate space `M`, used to check that maximal trap space enumeration rejects non-Boolean models with a clear error.
