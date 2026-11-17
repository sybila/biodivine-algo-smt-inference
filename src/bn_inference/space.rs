use std::fmt::{Display, Formatter};

/// A named symbolic subspace of an [`crate::bn_inference::InferenceProblem`] declared using
/// two states (`low` and `high`) that bound every variable from below and from above.
///
/// **Boolean only:** the value of a variable in a space is described by a [`SpaceLiteral`]: `0`
/// (`low = high = 0`), `1` (`low = high = 1`), or `*` (`low = 0`, `high = 1`). With `low > high`,
/// the value is "empty" (no literal describes it), and so is the whole space.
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

/// A single literal of a [`Space`]: `0`, `1`, or `*` (any value).
///
/// **Boolean only:** only Boolean literals are supported and `*` is the Boolean "any"
/// value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SpaceLiteral {
    Zero,
    One,
    Any,
}

impl Display for SpaceLiteral {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            SpaceLiteral::Zero => write!(f, "0"),
            SpaceLiteral::One => write!(f, "1"),
            SpaceLiteral::Any => write!(f, "*"),
        }
    }
}
