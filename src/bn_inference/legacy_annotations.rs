//! Readers of the legacy JSON annotations (deprecated but supported, both wild-type only):
//!
//! - `fix : <state> : {"<variable>": <value>, ...}`: a fixed point with listed values;
//! - `trap : <space> : {"<variable>": <values>, ...}`: a trap space with allowed values;
//!
//! Both JSON forms parse, plain and escaped as #`{...}`#. A repeated JSON key takes the last
//! value (the `serde_json` default).

use crate::bn_inference::constraints::{
    ConstraintStrings, SpaceIsTrapSpace, StateIsFixedPoint, ValueComparison,
    VariableInSpaceBinding, sorted_map,
};
use crate::bn_inference::{InferenceProblem, SpaceValue};
use anyhow::bail;
use biodivine_lib_param_bn::ModelAnnotation;
use std::collections::{BTreeMap, BTreeSet};

impl InferenceProblem {
    /// Read the legacy JSON fixed points `fix : <state> : {"<variable>": <value>, ...}`. Each
    /// one declares its state, asserts that it is a fixed point, and assigns the listed
    /// variables (all hard constraints). Rejected under a perturbation.
    pub(crate) fn initialize_json_fixed_points(
        &mut self,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        if let Some(perturbed) = annotation.get_child(&[ConstraintStrings::PERTURBED]) {
            for (name, node) in sorted_map(perturbed.children()) {
                if node.get_child(&[ConstraintStrings::FIX]).is_some() {
                    anyhow::bail!(
                        "`perturbed : {name} : fix` (JSON) is not supported; use `perturbed : {name} : state : fixed_point : <state> :` with comparisons"
                    );
                }
            }
        }
        let Some(root) = annotation.get_child(&[ConstraintStrings::FIX]) else {
            return Ok(());
        };

        for (state, node) in sorted_map(root.children()) {
            let Some(json) = node.value() else {
                anyhow::bail!("`fix : {state}` has no value; expected a JSON object");
            };
            let values: BTreeMap<String, u32> = serde_json::from_str(json)
                .map_err(|err| anyhow::anyhow!("Invalid JSON in `fix : {state}`: {err}"))?;

            // Collect the variable assignments.
            let mut assignments = Vec::new();
            for (variable_name, value) in values {
                let Some(variable) = self.find_variable(&variable_name) else {
                    anyhow::bail!("Unknown variable `{variable_name}` in `fix : {state}`");
                };
                assignments.push(ValueComparison::variable_assignment(state, variable, value));
            }

            // Declare the state, assert that it is a fixed point, and assign the variables.
            if !self.declare_state(state) {
                anyhow::bail!("State `{state}` is declared more than once.");
            }
            self.assert_constraint(StateIsFixedPoint::new(state))?;
            for assignment in assignments {
                self.assert_constraint(assignment)?;
            }
        }
        Ok(())
    }

    /// Read legacy JSON trap-space annotations `trap : <space> : {"<variable>": <values>, ...}`,
    /// where `<values>` is `0` (`[0, 0]`), `1` (`[1, 1]`), `"*"` (`[0, 1]`), or a non-empty
    /// array of these (the allowed values of the variable). Each one declares its space, requires
    /// it to be a trap space of the wild type ([`SpaceIsTrapSpace`]), and binds the listed
    /// variables to their allowed values ([`VariableInSpaceBinding`]). All of these are hard
    /// constraints.
    ///
    /// # Errors
    ///
    /// Fails on invalid JSON or space values, an unknown variable, a repeated space, a missing
    /// space name, any annotation nested under the space (e.g., `weight`), and a JSON trap space
    /// under a perturbation.
    pub(crate) fn initialize_json_trap_spaces(
        &mut self,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        if let Some(perturbed) = annotation.get_child(&[ConstraintStrings::PERTURBED]) {
            for (name, node) in sorted_map(perturbed.children()) {
                if node.get_child(&[ConstraintStrings::TRAP]).is_some() {
                    anyhow::bail!(
                        "`perturbed : {name} : trap` (JSON) is not supported; use `perturbed : {name} : space : trap_space : <space> :`"
                    );
                }
            }
        }
        let Some(root) = annotation.get_child(&[ConstraintStrings::TRAP]) else {
            return Ok(());
        };
        let trap = ConstraintStrings::TRAP;
        if let Some(value) = root.value() {
            anyhow::bail!(
                "Unexpected value `{value}` in `{trap}`; expected `{trap} : <name> : <json>`"
            );
        }
        for (space, node) in sorted_map(root.children()) {
            if let Some(key) = sorted_map(node.children()).into_keys().next() {
                anyhow::bail!(
                    "Unexpected `{key}` in `{trap} : {space}`; only a JSON object is expected"
                );
            }
            let Some(json) = node.value() else {
                anyhow::bail!("`{trap} : {space}` has no value; expected a JSON object");
            };
            let values: BTreeMap<String, serde_json::Value> = serde_json::from_str(json)
                .map_err(|err| anyhow::anyhow!("Invalid JSON in `{trap} : {space}`: {err}"))?;

            let mut bindings = Vec::new();
            for (variable_name, value) in values {
                let Some(variable) = self.find_variable(&variable_name) else {
                    anyhow::bail!("Unknown variable `{variable_name}` in `{trap} : {space}`");
                };
                let space_values = space_values_from_json(&value).map_err(|err| {
                    anyhow::anyhow!("Variable `{variable_name}` in `{trap} : {space}`: {err}")
                })?;

                // If all three values are possible, it only excludes the "empty" case, which
                // no space has since `low <= high` is asserted for every variable.
                if space_values.len() < 3 {
                    bindings.push(VariableInSpaceBinding::new(space, variable, space_values));
                }
            }

            self.declare_space(space)?;
            self.assert_constraint(SpaceIsTrapSpace::new(space))?;
            for binding in bindings {
                self.assert_constraint(binding)?;
            }
        }
        Ok(())
    }
}

/// Read the value of a variable in a space from JSON: the numbers `0` / `1`, or the strings `"0"` / `"1"` / `"*"`.
/// This is *Boolean only* for now.
fn space_value_from_json(value: &serde_json::Value) -> Result<SpaceValue, anyhow::Error> {
    let space_value = match value {
        serde_json::Value::Number(number) => match number.as_u64() {
            Some(0) => Some(SpaceValue::Zero),
            Some(1) => Some(SpaceValue::One),
            _ => None,
        },
        serde_json::Value::String(string) => match string.as_str() {
            "0" => Some(SpaceValue::Zero),
            "1" => Some(SpaceValue::One),
            "*" => Some(SpaceValue::Any),
            _ => None,
        },
        _ => None,
    };
    match space_value {
        Some(space_value) => Ok(space_value),
        None => bail!("`{value}` is not a space value (`0`, `1`, or `\"*\"`)"),
    }
}

/// Read the list of allowed values of one variable from JSON (e.g. `[1, "*"]` or `0`).
/// A single value is allowed without the brackets and is read as a singleton set; a list
/// must be non-empty. This is *Boolean only* for now.
fn space_values_from_json(
    value: &serde_json::Value,
) -> Result<BTreeSet<SpaceValue>, anyhow::Error> {
    match value {
        serde_json::Value::Array(values) if values.is_empty() => {
            bail!("An empty set of space values is not allowed")
        }
        serde_json::Value::Array(values) => values.iter().map(space_value_from_json).collect(),
        other => Ok(BTreeSet::from([space_value_from_json(other)?])),
    }
}
