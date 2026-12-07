use super::{Encoder, ProblemEncoder};
use crate::smt_solver::Solver;
use log::info;

impl ProblemEncoder {
    /// Bias `solver` towards spaces with `*` values: a symbolic `low` atom prefers `false` and
    /// a symbolic `high` atom `true`. Constant atoms and an atom shared by both bounds (both from
    /// value propagation) are skipped. A heuristic only: it changes which solution comes first,
    /// never the satisfiability or the solutions.
    ///
    /// **Boolean only:** the bound atoms are `Bool`.
    pub fn bias_subspaces_to_any(&self, solver: &mut Solver) {
        let mut atoms = Vec::new();
        for space in self.problem.spaces() {
            let space = self
                .problem
                .get_space(&space)
                .expect("Correctness violation: Space does not exist.");

            for var in self.problem.variables() {
                let low = self.state_atom(space.low(), var);
                let high = self.state_atom(space.high(), var);
                if low == high {
                    continue; // One atom for both bounds (value propagation).
                }
                for (atom, value) in [(low, false), (high, true)] {
                    let atom = atom
                        .as_bool()
                        .expect("Correctness violation: Space bound atoms are Boolean.");
                    if atom.as_bool().is_none() {
                        atoms.push((atom.clone(), value));
                    }
                }
            }
        }

        if !atoms.is_empty() {
            info!(
                "Trap spaces: {} space bound atom(s) biased towards `*`.",
                atoms.len()
            );
            solver.bias_atoms(&atoms);
        }
    }
}
