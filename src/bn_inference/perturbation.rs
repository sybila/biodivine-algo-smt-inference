use std::str::FromStr;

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

/// Perturbation mode: a given perturbation either `must` or `may` perturb a variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PerturbationMode {
    /// The variable must be perturbed (`perturbation : declare` in the input).
    Must,
    /// The variable may be perturbed, and the solver decides whether it is
    /// (`perturbation : candidate` in the input). All constraints under the same perturbation
    /// share the decision.
    May,
}

/// A perturbation entry describes how a perturbation perturbs one listed variable.
/// That includes the value to perturb to and the mode of perturbation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PerturbationEntry {
    pub value: PerturbationValue,
    pub mode: PerturbationMode,
}

impl PerturbationEntry {
    /// The variable must be fixed to `value`.
    pub fn must(value: PerturbationValue) -> PerturbationEntry {
        PerturbationEntry {
            value,
            mode: PerturbationMode::Must,
        }
    }

    /// The variable may be fixed to `value`, and the solver decides whether it is.
    pub fn may(value: PerturbationValue) -> PerturbationEntry {
        PerturbationEntry {
            value,
            mode: PerturbationMode::May,
        }
    }
}
