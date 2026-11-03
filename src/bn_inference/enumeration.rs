use crate::bn_inference::constraints::check_perturbation_exists;
use crate::bn_inference::constraints::check_state_exists;
use crate::bn_inference::constraints::check_variable_name_exists;
use crate::bn_inference::{InferenceProblem, PerturbedElement};
use anyhow::anyhow;
use regex::Regex;
use std::str::FromStr;
use std::sync::LazyLock;

/// Matches `$name` to identify functions.
static RE_DOLLAR_NAME: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^\$([a-zA-Z_][a-zA-Z0-9_]*)$").unwrap());

/// Matches `name/name`, `*/name`, `name/*`, and `*/*` to identify `state/variable` combinations.
static RE_NAME_SLASH_NAME: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^([a-zA-Z_][a-zA-Z0-9_]*|\*)/([a-zA-Z_][a-zA-Z0-9_]*|\*)$").unwrap()
});

/// Matches `@name/name->name` to identify a `perturbation/regulator->target` combination.
static RE_AT_NAME_SLASH_REGULATION: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^@([a-zA-Z_][a-zA-Z0-9_]*)/([a-zA-Z_][a-zA-Z0-9_]*)->([a-zA-Z_][a-zA-Z0-9_]*)$")
        .unwrap()
});

/// Matches `@name/name`, `@name/*`, and `@*/*` to identify `perturbation/variable` combinations.
static RE_AT_NAME_SLASH_NAME: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^@([a-zA-Z_][a-zA-Z0-9_]*|\*)/([a-zA-Z_][a-zA-Z0-9_]*|\*)$").unwrap()
});

/// Represents a single "object" that can be blocked during solution enumeration. When multiple
/// blocking atoms are defined, the enumerated solutions must differ in at least one atom.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum BlockingAtom {
    /// Blocks all variables valuations across all states (represented as `*/*`).
    AllStates,

    /// Block all variable valuations in the given state (represented as `state/*`).
    State(String),

    /// Block the valuations of the given variable across all states (represented as `*/variable`).
    Variable(String),

    /// Block the valuation of a single variable in a given state (represented as `state/variable`).
    VariableInState(String, String),

    /// Block all update functions using (represented as `$*`).
    AllFunctions,

    /// Block the partial specification of an update function given by the points that
    /// appear in the inference constraints (represented as `$variable`).
    ///
    /// Note (1): This does not actually enumerate *all* admissible update functions, only those
    /// that are "observably different" in the context of the SMT query. To enumerate all
    /// functions, we need to also enumerate all functions admissible under the point-wise
    /// partial function specification.
    ///
    /// Note (2): If the function is fully specified, this should not generate any additional
    /// constraints and will simply repeat the same result until other options for the remaining
    /// blocking atoms are exhausted.
    FunctionPoints(String),

    /// Block the perturbed elements (variables and regulations) of all perturbations
    /// (represented as `@*/*`).
    AllPerturbations,

    /// Block the perturbed elements (variables and regulations) of one perturbation
    /// (represented as `@perturbation/*`).
    Perturbation(String),

    /// Block how a perturbation perturbs one variable (represented as `@perturbation/variable`).
    ///
    /// For a candidate, this blocks whether it is perturbed, and its inferred value only when it
    /// is perturbed. A fixed value that must be perturbed is never blocked.
    PerturbationVariable(String, String),

    /// Block how a perturbation perturbs one regulation (represented as `@perturbation/regulator->target`).
    /// Same rules as for [`BlockingAtom::PerturbationVariable`].
    PerturbationRegulation(String, String, String),
}

impl BlockingAtom {
    /// Check that the blocking atom can be safely applied in the given [`InferenceProblem`].
    pub fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        match self {
            BlockingAtom::State(state_name) => check_state_exists(problem, state_name),
            BlockingAtom::Variable(var_name) | BlockingAtom::FunctionPoints(var_name) => {
                check_variable_name_exists(problem, var_name)?;
                Ok(())
            }
            BlockingAtom::VariableInState(state_name, var_name) => {
                check_state_exists(problem, state_name)?;
                check_variable_name_exists(problem, var_name)?;
                Ok(())
            }
            BlockingAtom::Perturbation(perturbation) => {
                check_perturbation_exists(problem, perturbation)
            }
            BlockingAtom::PerturbationVariable(perturbation, var_name) => {
                check_perturbation_exists(problem, perturbation)?;
                check_variable_name_exists(problem, var_name)?;
                let listed = problem
                    .find_variable(var_name)
                    .zip(problem.get_perturbation(perturbation))
                    .is_some_and(|(var, entries)| {
                        entries.contains_key(&PerturbedElement::Variable(var))
                    });
                if !listed {
                    anyhow::bail!(
                        "Variable `{var_name}` is not listed under perturbation `{perturbation}`."
                    );
                }
                Ok(())
            }
            BlockingAtom::PerturbationRegulation(perturbation, regulator, target) => {
                check_perturbation_exists(problem, perturbation)?;
                check_variable_name_exists(problem, regulator)?;
                check_variable_name_exists(problem, target)?;
                let listed = problem
                    .find_variable(regulator)
                    .zip(problem.find_variable(target))
                    .zip(problem.get_perturbation(perturbation))
                    .is_some_and(|((regulator, target), entries)| {
                        entries.contains_key(&PerturbedElement::Regulation { regulator, target })
                    });
                if !listed {
                    anyhow::bail!(
                        "Regulation `{regulator} -> {target}` is not listed under perturbation `{perturbation}`."
                    );
                }
                Ok(())
            }
            BlockingAtom::AllStates
            | BlockingAtom::AllFunctions
            | BlockingAtom::AllPerturbations => Ok(()),
        }
    }
}

impl FromStr for BlockingAtom {
    type Err = anyhow::Error;

    fn from_str(input: &str) -> Result<Self, Self::Err> {
        if input == "$*" {
            Ok(BlockingAtom::AllFunctions)
        } else if let Some(caps) = RE_DOLLAR_NAME.captures(input) {
            Ok(BlockingAtom::FunctionPoints(caps[1].to_string()))
        } else if let Some(caps) = RE_AT_NAME_SLASH_REGULATION.captures(input) {
            Ok(BlockingAtom::PerturbationRegulation(
                caps[1].to_string(),
                caps[2].to_string(),
                caps[3].to_string(),
            ))
        } else if let Some(caps) = RE_AT_NAME_SLASH_NAME.captures(input) {
            let perturbation = caps[1].to_string();
            let var_name = caps[2].to_string();
            match (perturbation.as_str(), var_name.as_str()) {
                ("*", "*") => Ok(BlockingAtom::AllPerturbations),
                ("*", _) => Err(anyhow!(
                    "Input `{input}` is not supported; use `@perturbation/{var_name}` or `@*/*`"
                )),
                (_, "*") => Ok(BlockingAtom::Perturbation(perturbation)),
                (_, _) => Ok(BlockingAtom::PerturbationVariable(perturbation, var_name)),
            }
        } else if let Some(caps) = RE_NAME_SLASH_NAME.captures(input) {
            let state_name = caps[1].to_string();
            let var_name = caps[2].to_string();
            match (state_name.as_str(), var_name.as_str()) {
                ("*", "*") => Ok(BlockingAtom::AllStates),
                ("*", _) => Ok(BlockingAtom::Variable(var_name)),
                (_, "*") => Ok(BlockingAtom::State(state_name)),
                (_, _) => Ok(BlockingAtom::VariableInState(state_name, var_name)),
            }
        } else {
            Err(anyhow!(
                "Input `{input}` is not an update function (`$name`), a state expression (`state/variable`), or a perturbation expression (`@perturbation/variable` or `@perturbation/regulator->target`)"
            ))
        }
    }
}

/// Settings of solution enumeration (see [`crate::bn_inference::ProblemEncoder::into_solver`]).
#[derive(Clone, Debug)]
pub struct EnumerationOptions {
    /// Enumerated solutions must differ in at least one of these atoms. An empty projection
    /// means all solutions are considered the same (i.e., at most one solution is enumerated).
    pub projection: Vec<BlockingAtom>,
    /// The maximum number of enumerated solutions (`None` means no limit).
    pub max_solutions: Option<usize>,
}
