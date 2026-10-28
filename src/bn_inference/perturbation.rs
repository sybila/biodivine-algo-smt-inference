use crate::bn_inference::InferenceProblem;
use biodivine_lib_param_bn::VariableId;
use std::str::FromStr;

/// What a perturbation entry perturbs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PerturbedElement {
    /// The output of the variable's update function is replaced by the value
    /// (`perturbation : declare` / `perturbation : candidate` in the input).
    Variable(VariableId),
    /// The `regulator` argument of the `target` update function is replaced by the value
    /// (`perturbation : regulation` / `perturbation : regulation_candidate` in the input).
    /// Other readers of `regulator` are unchanged.
    Regulation {
        regulator: VariableId,
        target: VariableId,
    },
}

impl PerturbedElement {
    /// The variable whose domain (and SMT type) the perturbation value has: the perturbed
    /// variable, or the regulator of a perturbed regulation.
    pub fn value_variable(&self) -> VariableId {
        match self {
            PerturbedElement::Variable(variable) => *variable,
            PerturbedElement::Regulation { regulator, .. } => *regulator,
        }
    }

    /// Human-readable name: `a` for a variable and `a -> b` for a regulation.
    ///
    /// # Panics
    ///
    /// The variables must exist in `problem`.
    pub fn name(&self, problem: &InferenceProblem) -> String {
        match self {
            PerturbedElement::Variable(variable) => problem[*variable].name.clone(),
            PerturbedElement::Regulation { regulator, target } => {
                format!("{} -> {}", problem[*regulator].name, problem[*target].name)
            }
        }
    }
}

/// Value that a perturbation fixes one variable to.
/// Can be either a fixed constant value or an inferred value chosen by the solver.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PerturbationValue {
    /// A constant value given in the input.
    Fixed(u32),
    /// A value chosen by the solver (`?` in the input). All constraints under the same
    /// perturbation share it.
    Inferred,
}

impl FromStr for PerturbationValue {
    type Err = anyhow::Error;

    /// Parse exactly `?` as [`PerturbationValue::Inferred`] and a `u32` as
    /// [`PerturbationValue::Fixed`].
    fn from_str(value: &str) -> Result<Self, Self::Err> {
        if value == "?" {
            Ok(PerturbationValue::Inferred)
        } else if let Ok(value) = value.parse::<u32>() {
            Ok(PerturbationValue::Fixed(value))
        } else {
            anyhow::bail!("`{value}` is not a number or `?`")
        }
    }
}

/// Perturbation mode: a given perturbation either `must` or `may` perturb an element.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PerturbationMode {
    /// The element must be perturbed (`perturbation : declare` / `perturbation : regulation`
    /// in the input).
    Must,
    /// The element may be perturbed, and the solver decides whether it is
    /// (`perturbation : candidate` / `perturbation : regulation_candidate` in the input). All constraints under the same perturbation
    /// share the decision.
    May,
}

/// A perturbation entry describes how a perturbation perturbs one listed element.
/// That includes the value to perturb to and the mode of perturbation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PerturbationEntry {
    pub value: PerturbationValue,
    pub mode: PerturbationMode,
}

impl PerturbationEntry {
    /// The element must be fixed to `value`.
    pub fn must(value: PerturbationValue) -> PerturbationEntry {
        PerturbationEntry {
            value,
            mode: PerturbationMode::Must,
        }
    }

    /// The element may be fixed to `value`, and the solver decides whether it is.
    pub fn may(value: PerturbationValue) -> PerturbationEntry {
        PerturbationEntry {
            value,
            mode: PerturbationMode::May,
        }
    }
}
