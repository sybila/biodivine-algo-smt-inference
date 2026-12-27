use crate::bn_inference::inference_problem::VariableData;
use crate::bn_inference::{Encoder, InferenceProblem, Space};
use anyhow::anyhow;
use biodivine_lib_param_bn::{ModelAnnotation, VariableId};
use std::collections::{BTreeMap, HashMap};
use z3::ast::Bool;

pub struct ConstraintStrings();

impl ConstraintStrings {
    pub const PRIORITY_CLASS: &str = "priority_class";
    pub const WEIGHT: &str = "weight";
    pub const STATE: &str = "state";
    pub const PERTURBATION: &str = "perturbation";
    pub const PERTURBED: &str = "perturbed";
    pub const FIXED_POINT: &str = "fixed_point";
    pub const COMPARISON: &str = "comparison";
    pub const DECLARE: &str = "declare";
    pub const MUST: &str = "must";
    pub const MAY: &str = "may";
    pub const VARIABLE: &str = "variable";
    pub const REGULATION: &str = "regulation";
    pub const ALL_FIXED_POINTS: &str = "all_fixed_points";
    pub const FIX: &str = "fix";
    pub const TRAP: &str = "trap";
    pub const SPACE: &str = "space";
    pub const TRAP_SPACE: &str = "trap_space";
    pub const SUBSPACE: &str = "subspace";
    pub const PROPER_SUBSPACE: &str = "proper_subspace";
    pub const DISJOINT: &str = "disjoint";
    pub const INTERSECTS: &str = "intersects";
    pub const IN: &str = "in";
    pub const WHEN: &str = "when";
    pub const THEN: &str = "then";

    pub const EQUAL: &str = "equal";
    pub const NOT_EQUAL: &str = "not_equal";
    pub const LESS: &str = "less";
    pub const LESS_EQUAL: &str = "less_equal";
    pub const GREATER: &str = "greater";
    pub const GREATER_EQUAL: &str = "greater_equal";
}

/// A helper function which ensures we always go through the model annotations in a sorted order.
pub fn sorted_map(
    annotations: &HashMap<String, ModelAnnotation>,
) -> BTreeMap<&String, &ModelAnnotation> {
    BTreeMap::from_iter(annotations.iter())
}

/// Check that `state` is a declared state that can be named directly. The bound states of a space
/// (`<space>__low` / `<space>__high`) are internal; its variables are `#<space>/<variable>`.
pub fn check_state_exists(problem: &InferenceProblem, state: &str) -> Result<(), anyhow::Error> {
    if !problem.has_state(state) {
        anyhow::bail!("State `{state}` not found.");
    }
    if problem.is_space_bound(state) {
        anyhow::bail!(
            "State `{state}` is an internal bound of a space and cannot be named; use `#<space>/<variable>` instead."
        );
    }
    Ok(())
}

/// The `(low, high)` bound atoms of `variable` in `space`. **Boolean only:** space atoms are
/// `Bool`.
///
/// # Panics
///
/// The space must exist (checked by validation).
pub(crate) fn space_bounds(
    encoder: &dyn Encoder,
    space: &str,
    variable: VariableId,
) -> (Bool, Bool) {
    let space = encoder
        .problem()
        .get_space(space)
        .expect("Correctness violation: Space does not exist.");
    let bound = |state: &str| {
        encoder
            .state_atom(state, variable)
            .as_bool()
            .expect("Correctness violation: Space atoms must be `Bool`.")
            .clone()
    };
    (bound(space.low()), bound(space.high()))
}

pub fn check_space_exists<'a>(
    problem: &'a InferenceProblem,
    space: &str,
) -> Result<&'a Space, anyhow::Error> {
    problem
        .get_space(space)
        .ok_or_else(|| anyhow!("Space `{space}` not found."))
}

pub fn check_perturbation_exists(
    problem: &InferenceProblem,
    perturbation: &str,
) -> Result<(), anyhow::Error> {
    if !problem.has_perturbation(perturbation) {
        anyhow::bail!("Perturbation `{perturbation}` not found.");
    }
    Ok(())
}

pub fn check_variable_exists(
    problem: &InferenceProblem,
    variable: VariableId,
) -> Result<&VariableData, anyhow::Error> {
    problem
        .get_variable(variable)
        .ok_or_else(|| anyhow!("Variable `{:?}` not found.", variable))
}

pub fn check_variable_name_exists<'a>(
    problem: &'a InferenceProblem,
    variable: &str,
) -> Result<&'a VariableData, anyhow::Error> {
    problem
        .find_variable(variable)
        .and_then(|var| problem.get_variable(var))
        .ok_or_else(|| anyhow!("Variable `{variable}` not found."))
}

pub fn check_regulator_exists(
    problem: &InferenceProblem,
    target: VariableId,
    regulator: VariableId,
) -> Result<(), anyhow::Error> {
    let target_data = check_variable_exists(problem, target)?;
    if target_data.regulator_index(regulator).is_none() {
        anyhow::bail!("Variable `{target:?}` not regulated by `{regulator:?}`");
    }
    Ok(())
}

pub fn check_variable_domain(
    problem: &InferenceProblem,
    variable: VariableId,
    value: u32,
) -> Result<(), anyhow::Error> {
    let data = check_variable_exists(problem, variable)?;
    if value < data.domain.0 || value > data.domain.1 {
        anyhow::bail!(
            "Value `{value}` not valid for domain `[{},{}]` of variable `{variable:?}`.",
            data.domain.0,
            data.domain.1
        );
    }
    Ok(())
}
