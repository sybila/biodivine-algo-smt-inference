//! Readers of the legacy JSON annotations (deprecated, but supported):
//!
//! - `fix : <state> : {"<variable>": <value>, ...}`: a fixed point with listed values;
//! - `trap : <space> : {"<variable>": <values>, ...}`: a space with allowed values, also as
//!   `perturbed : <perturbation> : trap : ...` (a trap space of the perturbed network).
//!
//! Both JSON forms parse, plain and escaped as #`{...}`#. A repeated JSON key takes the last
//! value (the `serde_json` default).

use crate::bn_inference::constraints::{
    ConstraintStrings, SpaceIsTrapSpace, SpaceVariablesBinding, StateIsFixedPoint, ValueComparison,
    sorted_map,
};
use crate::bn_inference::{InferenceProblem, SpaceValue};
use anyhow::bail;
use biodivine_lib_param_bn::ModelAnnotation;
use std::collections::{BTreeMap, BTreeSet};

impl InferenceProblem {
    /// Read the legacy JSON fixed points `fix : <state> : {"<variable>": <value>, ...}`. Each
    /// one declares its state, asserts that it is a fixed point, and assigns the listed
    /// variables (all hard constraints).
    pub(crate) fn initialize_json_fixed_points(
        &mut self,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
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

    /// Read the legacy JSON trap spaces of the wild type (`trap : ...`) and of every declared
    /// perturbation (`perturbed : <perturbation> : trap : ...`), see
    /// [`Self::initialize_json_trap_spaces_of`].
    pub(crate) fn initialize_json_trap_spaces(
        &mut self,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        self.initialize_json_trap_spaces_of(annotation, None)?;
        for perturbation in Vec::from_iter(self.perturbations()) {
            let path = [ConstraintStrings::PERTURBED, perturbation.as_str()];
            if let Some(annotation) = annotation.get_child(&path) {
                self.initialize_json_trap_spaces_of(annotation, Some(perturbation.as_str()))?;
            }
        }
        Ok(())
    }

    /// Read legacy JSON trap-space annotations `trap : <space> : {"<variable>": <values>, ...}`,
    /// where `<values>` is `0` (`[0, 0]`), `1` (`[1, 1]`), `"*"` (`[0, 1]`), or a non-empty
    /// array of these (the allowed values
    /// of the variable). Each one declares its space, requires it to be a trap space
    /// ([`SpaceIsTrapSpace`], under `perturbation` if given), and binds the listed variables to
    /// their allowed values ([`SpaceVariablesBinding`]; a state constraint, so it is not
    /// perturbed). All of these are hard constraints.
    ///
    /// Under a perturbation, `annotation` is the `perturbed : <perturbation>` node.
    ///
    /// # Errors
    ///
    /// Fails on invalid JSON or space values, an unknown variable, a repeated space, a missing
    /// space name, or any annotation nested under the space (e.g., `weight`).
    fn initialize_json_trap_spaces_of(
        &mut self,
        annotation: &ModelAnnotation,
        perturbation: Option<&str>,
    ) -> Result<(), anyhow::Error> {
        let Some(root) = annotation.get_child(&[ConstraintStrings::TRAP]) else {
            return Ok(());
        };
        // The annotation path, for error messages.
        let trap = match perturbation {
            Some(name) => format!("perturbed : {name} : trap"),
            None => "trap".to_string(),
        };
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

            let mut allowed_values = BTreeMap::new();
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
                    allowed_values.insert(variable, space_values);
                }
            }

            self.declare_space(space)?;
            match perturbation {
                Some(name) => {
                    self.assert_perturbed_constraint(name, SpaceIsTrapSpace::new(space))?
                }
                None => self.assert_constraint(SpaceIsTrapSpace::new(space))?,
            }
            if !allowed_values.is_empty() {
                self.assert_constraint(SpaceVariablesBinding::new(space, allowed_values))?;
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
