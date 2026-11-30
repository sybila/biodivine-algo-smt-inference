use super::ProblemEncoder;
use crate::bn_inference::constraints::{ValueComparison, VariableInSpaceBinding};
use crate::smt_solver::utils::TypedAst;
use biodivine_lib_param_bn::VariableId;
use log::{debug, info};

impl ProblemEncoder {
    /// Go through the inference constraints, find those that fix value of some state atom, and
    /// replace that atom by the constant (or, for `low = high` of a space, one bound atom by the
    /// other). The constraints themselves are still asserted, so propagation never changes the
    /// result, it only removes redundant atoms.
    ///
    /// Propagated are `state/var = constant` comparisons ([`ValueComparison::as_assignment`]) and
    /// the bounds that a [`VariableInSpaceBinding`] fixes. An atom that is already a constant is
    /// kept: a conflicting value makes the problem unsatisfiable through the asserted
    /// constraints. **Equivalences are not propagated transitively**.
    ///
    /// Only hard constraints are propagated: a soft one (wrapped in a `SoftConstraint`) must stay
    /// violable. This holds under every soft constraint strategy (also `HARD`, so that it behaves
    /// exactly like `ENFORCED` apart from the optimization backend).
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
            // Bindings of variables in spaces, `#<space>/<variable> in {0, 1, *}` (`[0, 0]`,
            // `[1, 1]`, `[0, 1]`)
            if let Some(binding) = constraint.downcast_ref::<VariableInSpaceBinding>() {
                self.collect_variable_in_space_binding(binding, &mut values, &mut equivalences);
            }
        }

        let mut propagated_values = 0;
        for (state, var, value) in values {
            propagated_values += usize::from(self.propagate_state_value(&state, var, value));
        }
        let mut propagated_equivalences = 0;
        for (state_a, state_b, var) in equivalences {
            propagated_equivalences +=
                usize::from(self.propagate_state_value_equivalence(&state_a, &state_b, var));
        }
        if propagated_values + propagated_equivalences > 0 {
            info!(
                "Propagated {propagated_values} value(s) and {propagated_equivalences} equivalence(s) of state atoms."
            );
        }
    }

    /// The bounds that `binding` fixes ([`VariableInSpaceBinding::fixed_bounds`], the same closed
    /// form as its assertion): constant values, and a `low = high` equivalence for `{0, 1}`.
    ///
    /// **Boolean only:** the values are `0` / `1` of `Bool` bound atoms.
    fn collect_variable_in_space_binding(
        &self,
        binding: &VariableInSpaceBinding,
        values: &mut Vec<(String, VariableId, u32)>,
        equivalences: &mut Vec<(String, String, VariableId)>,
    ) {
        let space = self
            .problem
            .get_space(binding.space())
            .expect("Correctness violation: Space does not exist.");
        let (low, high) = (space.low().to_string(), space.high().to_string());
        let variable = binding.variable();
        let (fixed_low, fixed_high, equal) = binding.fixed_bounds();
        if let Some(value) = fixed_low {
            values.push((low.clone(), variable, u32::from(value)));
        }
        if let Some(value) = fixed_high {
            values.push((high.clone(), variable, u32::from(value)));
        }
        if equal {
            equivalences.push((low, high, variable));
        }
    }

    /// Replace the atom of `variable` in `state` by the constant `value`, unless it is already a
    /// constant. Returns whether the atom was replaced.
    fn propagate_state_value(&mut self, state: &str, variable: VariableId, value: u32) -> bool {
        let atom = self.state_atom_mut(state, variable);
        if atom.as_value().is_some() {
            return false;
        }
        *atom = atom.ast_type().new_value(value);
        let name = &self.problem[variable].name;
        debug!("Propagated value of `{name}` in state `{state}` to `{value}`.");
        true
    }

    /// Make the atoms of `variable` in two states equal: if one is a constant, the other becomes
    /// the same constant, if neither is, the atom in `state_b` becomes the one in `state_a`. Two
    /// constants are kept. Returns whether an atom was replaced.
    fn propagate_state_value_equivalence(
        &mut self,
        state_a: &str,
        state_b: &str,
        variable: VariableId,
    ) -> bool {
        let atom_a = self.state_atom_mut(state_a, variable).clone();
        let atom_b = self.state_atom_mut(state_b, variable).clone();
        match (atom_a.as_value(), atom_b.as_value()) {
            (Some(_), Some(_)) => return false,
            (None, Some(_)) => *self.state_atom_mut(state_a, variable) = atom_b,
            (Some(_), None) | (None, None) => *self.state_atom_mut(state_b, variable) = atom_a,
        }
        let name = &self.problem[variable].name;
        debug!("Propagated equivalence of `{name}` in states `{state_a}` and `{state_b}`.");
        true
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
