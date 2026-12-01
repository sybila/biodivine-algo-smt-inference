use crate::bn_inference::constraints::check_perturbation_exists;
use crate::bn_inference::constraints::check_space_exists;
use crate::bn_inference::constraints::check_state_exists;
use crate::bn_inference::constraints::check_variable_name_exists;
use crate::bn_inference::{InferenceProblem, PerturbedElement};
use crate::smt_solver::extensions::projection_enumeration::PointBlockingStrategy;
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

/// Matches `#name/name`, `#*/name`, `#name/*`, and `#*/*` to identify `space/variable` combinations.
static RE_HASH_NAME_SLASH_NAME: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^#([a-zA-Z_][a-zA-Z0-9_]*|\*)/([a-zA-Z_][a-zA-Z0-9_]*|\*)$").unwrap()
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
///
/// Update functions ([`BlockingAtom::AllFunctions`], [`BlockingAtom::FunctionPoints`]) are blocked
/// by their partial specification, given by the function points that appear in the inference
/// constraints:
/// - This does not actually enumerate *all* admissible update functions, only those that are
///   "observably different" in the context of the SMT query. To enumerate all functions, we would
///   need to also enumerate all functions admissible under the point-wise partial specification.
/// - A fully specified function generates no additional constraints, so it simply repeats the same
///   result until the options for the remaining blocking atoms are exhausted.
/// - Specifications of functions (trap spaces, update functions on spaces) add no function points.
///   The networks they allow are therefore not told apart, and how many are reported depends on
///   the encoding (the quantified-individual one can expand quantifiers into applications).
/// - Each combination of the projected functions is reported at most once. How many combinations
///   are merged into one reported solution depends on
///   [`EnumerationOptions::point_blocking_strategy`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum BlockingAtom {
    /// Blocks all variables valuations across all states (represented as `*/*`). Here and in
    /// `*/variable`, the bound states of spaces are skipped; naming one in `state/*` or
    /// `state/variable` is an error. `low` and `high` states defined for spaces are projected
    /// by the `#` atoms ([`BlockingAtom::AllSpaces`] and the following ones).
    AllStates,

    /// Block all variable valuations in the given state (represented as `state/*`).
    State(String),

    /// Block the valuations of the given variable across all states (represented as `*/variable`).
    /// This does not block the values of the variable in spaces, use
    /// [`BlockingAtom::SpaceVariable`] for that.
    Variable(String),

    /// Block the valuation of a single variable in a given state (represented as `state/variable`).
    VariableInState(String, String),

    /// Block the values (`0` = `[0, 0]`, `1` = `[1, 1]`, `*` = `[0, 1]`) of all
    /// variables in all spaces (represented as `#*/*`).
    /// A space value is blocked through both bounds of the space (a space is never empty).
    AllSpaces,

    /// Block the values of all variables in the given space (represented as `#space/*`).
    Space(String),

    /// Block the values of the given variable in all spaces (represented as `#*/var`).
    SpaceVariable(String),

    /// Block the value of a single variable in a given space (represented as
    /// `#space/var`).
    VariableInSpace(String, String),

    /// Block the partial specifications of all update functions (represented as `$*`).
    /// See [`BlockingAtom`] for how update functions are blocked.
    AllFunctions,

    /// Block the partial specification of the given update function (represented as
    /// `$variable`). See [`BlockingAtom`] for how update functions are blocked.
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

    /// Block the soft constraints violated by a solution (represented as `%soft`): every later
    /// solution must satisfy at least one soft constraint that the solution violates. Under
    /// optimization (the only supported soft constraint strategy), this enumerates the solutions
    /// with maximal sets of satisfied soft constraints, cheapest first.
    MaximalSoftConstraints,
}

impl BlockingAtom {
    /// Check that the blocking atom can be safely applied in the given [`InferenceProblem`].
    pub fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        match self {
            BlockingAtom::State(state_name) => check_projected_state(problem, state_name),
            BlockingAtom::Space(space) => check_space_exists(problem, space).map(|_| ()),
            BlockingAtom::VariableInSpace(space, var_name) => {
                check_space_exists(problem, space)?;
                check_variable_name_exists(problem, var_name)?;
                Ok(())
            }
            BlockingAtom::Variable(var_name)
            | BlockingAtom::SpaceVariable(var_name)
            | BlockingAtom::FunctionPoints(var_name) => {
                check_variable_name_exists(problem, var_name)?;
                Ok(())
            }
            BlockingAtom::VariableInState(state_name, var_name) => {
                check_projected_state(problem, state_name)?;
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
            | BlockingAtom::AllSpaces
            | BlockingAtom::AllFunctions
            | BlockingAtom::AllPerturbations
            | BlockingAtom::MaximalSoftConstraints => Ok(()),
        }
    }
}

/// A state named in a projection must exist and must not be a bound state of a space.
fn check_projected_state(problem: &InferenceProblem, state: &str) -> Result<(), anyhow::Error> {
    check_state_exists(problem, state)?;
    if problem.is_space_bound(state) {
        anyhow::bail!(
            "State `{state}` is a bound of a space and cannot be projected; project the space instead (`#space/variable`)."
        );
    }
    Ok(())
}

impl FromStr for BlockingAtom {
    type Err = anyhow::Error;

    fn from_str(input: &str) -> Result<Self, Self::Err> {
        if input == "$*" {
            Ok(BlockingAtom::AllFunctions)
        } else if input == "%soft" {
            Ok(BlockingAtom::MaximalSoftConstraints)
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
        } else if let Some(caps) = RE_HASH_NAME_SLASH_NAME.captures(input) {
            let space_name = caps[1].to_string();
            let var_name = caps[2].to_string();
            match (space_name.as_str(), var_name.as_str()) {
                ("*", "*") => Ok(BlockingAtom::AllSpaces),
                ("*", _) => Ok(BlockingAtom::SpaceVariable(var_name)),
                (_, "*") => Ok(BlockingAtom::Space(space_name)),
                (_, _) => Ok(BlockingAtom::VariableInSpace(space_name, var_name)),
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
                "Input `{input}` is not an update function (`$name`), a state expression (`state/variable`), a space expression (`#space/variable`), a perturbation expression (`@perturbation/variable` or `@perturbation/regulator->target`), or `%soft`"
            ))
        }
    }
}

/// Settings of solution enumeration (see [`crate::bn_inference::ProblemEncoder::into_solver`]).
///
/// The default has an empty projection (i.e., at most one solution), no limit, the default
/// [`PointBlockingStrategy`], and enumerates all solutions (not only optimal ones).
#[derive(Clone, Debug, Default)]
pub struct EnumerationOptions {
    /// Enumerated solutions must differ in at least one of these atoms. An empty projection
    /// means all solutions are considered the same (i.e., at most one solution is enumerated).
    pub projection: Vec<BlockingAtom>,
    /// The maximum number of enumerated solutions (`None` means no limit).
    pub max_solutions: Option<usize>,
    /// Which points of the projected update functions are blocked.
    pub point_blocking_strategy: PointBlockingStrategy,
    /// Only enumerate optimal solutions (requires the solver with `ENFORCED` soft constraint strategy).
    pub optimal_only: bool,
}
