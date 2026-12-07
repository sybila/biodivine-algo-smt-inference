use std::fmt::{Display, Formatter};
use std::str::FromStr;

/// A named symbolic subspace of an [`crate::bn_inference::InferenceProblem`] declared using
/// two states (`low` and `high`) that bound every variable from below and from above.
///
/// **Boolean only:** the value of a variable in a space is described by a [`SpaceValue`]: `0`
/// (`low = high = 0`), `1` (`low = high = 1`), or `*` (`low = 0`, `high = 1`). With `low > high`,
/// the value implies "empty" (no value `0`, `1`, `*` describes it), and so is the whole space; the solver
/// asserts that no space is empty (`ProblemEncoder::assert_into`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Space {
    low: String,
    high: String,
}

impl Space {
    /// The space `name`, bounded by the states `{name}__low` and `{name}__high`.
    pub(crate) fn new(name: &str) -> Space {
        Space {
            low: format!("{name}__low"),
            high: format!("{name}__high"),
        }
    }

    /// The name of the `low` state (with the lower bounds).
    pub fn low(&self) -> &str {
        &self.low
    }

    /// The name of the `high` state (with the upper bounds).
    pub fn high(&self) -> &str {
        &self.high
    }
}

/// The value of a variable in a [`Space`]: the interval `[low, high]` of its Boolean values, `0`
/// (`[0, 0]`), `1` (`[1, 1]`), or `*` (`[0, 1]`, any value). An empty interval (`low > high`) has
/// no `SpaceValue`.
///
/// **Boolean only:** only Boolean space values are supported and `*` is the Boolean "any"
/// value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SpaceValue {
    /// `0`: the interval `[0, 0]` (`low = high = 0`).
    Zero,
    /// `1`: the interval `[1, 1]` (`low = high = 1`).
    One,
    /// `*`: the interval `[0, 1]` (`low = 0`, `high = 1`).
    Any,
}

impl Display for SpaceValue {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            SpaceValue::Zero => write!(f, "0"),
            SpaceValue::One => write!(f, "1"),
            SpaceValue::Any => write!(f, "*"),
        }
    }
}

impl FromStr for SpaceValue {
    type Err = anyhow::Error;

    /// Parse exactly `0` (for `[0, 0]`), `1` (for `[1, 1]`), or `*` (for `[0, 1]`).
    fn from_str(value: &str) -> Result<Self, Self::Err> {
        match value {
            "0" => Ok(SpaceValue::Zero),
            "1" => Ok(SpaceValue::One),
            "*" => Ok(SpaceValue::Any),
            _ => anyhow::bail!("`{value}` is not a space value (`0`, `1`, or `*`)"),
        }
    }
}
