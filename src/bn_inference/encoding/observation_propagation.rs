use super::ProblemEncoder;
use crate::bn_inference::SpaceLiteral;
use crate::bn_inference::constraints::{SpaceVariablesBinding, ValueComparison};
use crate::smt_solver::utils::TypedAst;
use biodivine_lib_param_bn::VariableId;
use log::info;

impl ProblemEncoder {
    /// Go through the inference constraints, find those that fix value of some state atom, and
    /// replace that atom by the constant (or, for `low = high` of a space, one bound atom by the
    /// other). The constraints themselves are still asserted, so propagation never changes the
    /// result, it only removes redundant atoms.
    ///
    /// Propagated are `state/var = constant` comparisons ([`ValueComparison::as_assignment`]) and
    /// the bounds that a [`SpaceVariablesBinding`] fixes. An atom that is already a constant is
    /// kept: a conflicting value makes the problem unsatisfiable through the asserted
    /// constraints. **Equivalences are not propagated transitively**.
    ///
    /// Value propagation fixes shared state atoms, so the perturbation of a constraint is
    /// ignored.
    pub(super) fn propagate_observations(&mut self) {
        // The constraints are owned by the problem, so collect what to propagate first.
        let mut values = Vec::new();
        let mut equivalences = Vec::new();
        for (constraint, _) in self.problem.constraints() {
            // Value comparisons `state/var = const`
            if let Some(constraint) = constraint.downcast_ref::<ValueComparison>()
                && let Some((state, var, value)) = constraint.as_assignment()
            {
                values.push((state, var, value));
            }
            // Space variable bindings `space/var in {0, 1, *}`
            if let Some(binding) = constraint.downcast_ref::<SpaceVariablesBinding>() {
                self.collect_space_variable_bindings(binding, &mut values, &mut equivalences);
            }
        }

        for (state, var, value) in values {
            self.propagate_state_value(&state, var, value);
        }
        for (state_a, state_b, var) in equivalences {
            self.propagate_state_value_equivalence(&state_a, &state_b, var);
        }
    }

    /// The bounds that `binding` fixes: constant values, and `low = high` equivalences for
    /// literal options `{0, 1}`. This mirrors the closed forms of [`SpaceVariablesBinding`]'s
    /// assertion.
    ///
    /// **Boolean only:** the values are `0` / `1` of `Bool` bound atoms.
    fn collect_space_variable_bindings(
        &self,
        binding: &SpaceVariablesBinding,
        values: &mut Vec<(String, VariableId, u32)>,
        equivalences: &mut Vec<(String, String, VariableId)>,
    ) {
        let space = self
            .problem
            .get_space(binding.space())
            .expect("Correctness violation: Space does not exist.");
        let (low, high) = (space.low().to_string(), space.high().to_string());

        for (&var, literals) in binding.allowed_values() {
            // Triplet of indicators for the possible space literals `{0, 1, *}`
            let allowed = [SpaceLiteral::Zero, SpaceLiteral::One, SpaceLiteral::Any]
                .map(|literal| literals.contains(&literal));

            let (low_value, high_value) = match allowed {
                // [low, high] = [0, 0]
                [true, false, false] => (Some(0), Some(0)),
                // [low, high] = [1, 1]
                [false, true, false] => (Some(1), Some(1)),
                // [low, high] = [0, 1]
                [false, false, true] => (Some(0), Some(1)),
                // [low, high] = [0, ?]
                [true, false, true] => (Some(0), None),
                // [low, high] = [?, 1]
                [false, true, true] => (None, Some(1)),
                // [low, high] = [0, 0] | [1, 1]: no constant, but `low = high`.
                [true, true, false] => {
                    equivalences.push((low.clone(), high.clone(), var));
                    (None, None)
                }
                // unconstrained (only low <= high): nothing to propagate.
                [true, true, true] | [false, false, false] => (None, None),
            };
            if let Some(value) = low_value {
                values.push((low.clone(), var, value));
            }
            if let Some(value) = high_value {
                values.push((high.clone(), var, value));
            }
        }
    }

    /// Replace the atom of `variable` in `state` by the constant `value`, unless it is already a
    /// constant.
    fn propagate_state_value(&mut self, state: &str, variable: VariableId, value: u32) {
        let atom = self.state_atom_mut(state, variable);
        if atom.as_value().is_some() {
            return;
        }
        *atom = atom.ast_type().new_value(value);
        info!("Propagated value of `{variable:?}` in state `{state}` to `{value}`.");
    }

    /// Make the atoms of `variable` in two states equal: if one is a constant, the other becomes
    /// the same constant, if neither is, the atom in `state_b` becomes the one in `state_a`. Two
    /// constants are kept.
    fn propagate_state_value_equivalence(
        &mut self,
        state_a: &str,
        state_b: &str,
        variable: VariableId,
    ) {
        let atom_a = self.state_atom_mut(state_a, variable).clone();
        let atom_b = self.state_atom_mut(state_b, variable).clone();
        match (atom_a.as_value(), atom_b.as_value()) {
            (Some(_), Some(_)) => return,
            (None, Some(_)) => *self.state_atom_mut(state_a, variable) = atom_b,
            (Some(_), None) | (None, None) => *self.state_atom_mut(state_b, variable) = atom_a,
        }
        info!("Propagated equivalence of `{variable:?}` in states `{state_a}` and `{state_b}`.");
    }

    /// The atom of `variable` in `state`, for replacement.
    ///
    /// # Panics
    ///
    /// The state and the variable must exist.
    fn state_atom_mut(&mut self, state: &str, variable: VariableId) -> &mut TypedAst {
        self.state_atoms
            .get_mut(state)
            .and_then(|atoms| atoms.get_mut(&variable))
            .expect("Correctness violation: State atom does not exist.")
    }
}
