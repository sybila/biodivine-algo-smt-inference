There are the following test models:

Simplest parsing and "won't panic" tests:
- `simple-trap.aeon`
    - Minimal 3-variable PSBN with no monotonicity/essentiality, one trap space with single-valued variable specification.
- `two-trap-monotone.aeon`
    - 3-variable PSBN with both monotonicity and essentiality, two trap spaces with more complex variable specification.

Satisfiable:
- `fully-spec-fp.aeon`
    - Simple 3-variable fully specified BN with two fixed points as trap spaces.
- `fully-spec-trap-hierarchy.aeon`
    - Simple 3-variable fully specified BN with a trap space hierarchy (6 trap spaces).
- `trap-hierarchy.aeon`
    - Simple 3-variable PSBN with a with a trap space hierarchy (6 trap spaces) forcing one sat solution.
- `fully-spec-constraint-combination.aeon`
    - Simple 3-variable PSBN with a with a trap space specification and additional fixed-point contraints declared using value comparisons.

Unsatisfiable:
- `fully-spec-fp-unsat.aeon`
    - Simple 3-variable fully specified BN with two fixed points as trap spaces that are not compatible with the functions.
- `fully-spec-unsat.aeon`
    - Simple fully specified BN with a trap space that is not compatible with the functions.
- `monotone-unsat.aeon`
    - 3-variable PSBN with both monotonicity and essentiality and two trap spaces that are together not compatible with the regulation properties.
