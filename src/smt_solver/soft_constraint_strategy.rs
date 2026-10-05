/// Different ways the solver can react when encountering a soft constraint. The `FORBIDDEN`,
/// `IGNORED`, and `HARD` strategies can be implemented using [`z3::Solver`]; only the
/// `ENFORCED` strategy requires [`z3::Optimize`] (using [`z3::Solver`] with this strategy
/// causes a runtime error).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SoftConstraintStrategy {
    /// The solver should throw a runtime error when encountering a soft constraint.
    FORBIDDEN,
    /// The solver should silently ignore all soft constraints, only enforcing hard constraints.
    IGNORED,
    /// The solver should assert all soft constraints as hard constraints.
    HARD,
    /// The solver must actually optimize all encountered soft constraints.
    ENFORCED,
}
