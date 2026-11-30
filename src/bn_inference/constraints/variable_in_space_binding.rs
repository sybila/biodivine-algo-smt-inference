use crate::bn_inference::constraints::{check_space_exists, check_variable_exists};
use crate::bn_inference::impl_simple_as_inference_constraint;
use crate::bn_inference::{Encoder, InferenceProblem, SimpleInferenceConstraint, SpaceValue};
use anyhow::Error;
use biodivine_lib_param_bn::VariableId;
use std::collections::BTreeSet;
use z3::ast::Bool;

/// Constrains the value of one variable in a [`crate::bn_inference::Space`] to one of a set of
/// allowed values (the binding of `#<space>/<variable>`). Currently, only Boolean values are
/// supported:
///
/// - `0` is the interval `[0, 0]`: both bounds are zero (`low = high = 0`).
/// - `1` is the interval `[1, 1]`: both bounds are one (`low = high = 1`).
/// - `*` is the interval `[0, 1]`: the bounds span both values (`low = 0`, `high = 1`).
///
/// Read from a space comparison `comparison : <in|equal|not_equal> : #<space>/<variable> : ...`
/// ([`crate::bn_inference::constraints::read_comparisons`]), or one per listed variable from the
/// legacy JSON `trap` annotation.
///
/// **Boolean only:** the bound atoms are `Bool` (`ProblemEncoder::prepare` rejects a problem
/// with spaces and multivalued variables).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VariableInSpaceBinding {
    space: String,
    variable: VariableId,
    /// The allowed values.
    values: BTreeSet<SpaceValue>,
}

impl VariableInSpaceBinding {
    pub fn new(space: &str, variable: VariableId, values: BTreeSet<SpaceValue>) -> Self {
        VariableInSpaceBinding {
            space: space.to_string(),
            variable,
            values,
        }
    }

    /// The name of the space.
    pub fn space(&self) -> &str {
        &self.space
    }

    /// The bound variable.
    pub fn variable(&self) -> VariableId {
        self.variable
    }

    /// The allowed values.
    pub fn values(&self) -> &BTreeSet<SpaceValue> {
        &self.values
    }

    /// The allowed values as constraints on the bounds: the constant of `low` and of `high`
    /// (`None` if not fixed), and whether `low = high` (only relevant for allowed values `{0, 1}`).
    /// Since every space has `low <= high`, these describe the allowed values exactly.
    /// Used by both the assertion and the value propagation.
    pub(crate) fn fixed_bounds(&self) -> (Option<bool>, Option<bool>, bool) {
        let allowed = [SpaceValue::Zero, SpaceValue::One, SpaceValue::Any]
            .map(|value| self.values.contains(&value));
        match allowed {
            // [low, high] = [0, 0]
            [true, false, false] => (Some(false), Some(false), false),
            // [low, high] = [1, 1]
            [false, true, false] => (Some(true), Some(true), false),
            // [low, high] = [0, 1]
            [false, false, true] => (Some(false), Some(true), false),
            // [low, high] = [0, ?]
            [true, false, true] => (Some(false), None, false),
            // [low, high] = [?, 1]
            [false, true, true] => (None, Some(true), false),
            // [low, high] = [0, 0] | [1, 1]
            [true, true, false] => (None, None, true),
            // Any non-empty interval.
            [true, true, true] => (None, None, false),
            [false, false, false] => {
                unreachable!("Correctness violation: Validation rejects an empty set.")
            }
        }
    }
}

impl SimpleInferenceConstraint for VariableInSpaceBinding {
    /// Checks that the space and the variable exist and that at least one value is allowed.
    fn validate(&self, problem: &InferenceProblem) -> Result<(), Error> {
        check_space_exists(problem, &self.space)?;
        let data = check_variable_exists(problem, self.variable)?;
        if self.values.is_empty() {
            anyhow::bail!(
                "Variable `{}` has no allowed values in space `{}`.",
                data.name,
                self.space
            );
        }
        Ok(())
    }

    /// The closed form of the allowed values (`fixed_bounds`) over the bounds of the
    /// variable in the space.
    fn mk_assertion(&self, encoder: &dyn Encoder) -> Result<Bool, Error> {
        let space = encoder
            .problem()
            .get_space(&self.space)
            .expect("Correctness violation: Space does not exist.");

        let bound = |state: &str| {
            encoder
                .state_atom(state, self.variable)
                .as_bool()
                .expect("Correctness violation: Space atoms must be `Bool`.")
                .clone()
        };
        let (low, high) = (bound(space.low()), bound(space.high()));

        // A formula for a Boolean bound fixed to `true` is the bound itself, one fixed to `false` is its negation.
        let fixed = |atom: &Bool, value: bool| if value { atom.clone() } else { atom.not() };

        let (fixed_low, fixed_high, bounds_equal) = self.fixed_bounds();
        let mut conjuncts = Vec::new();
        conjuncts.extend(fixed_low.map(|value| fixed(&low, value)));
        conjuncts.extend(fixed_high.map(|value| fixed(&high, value)));
        if bounds_equal {
            conjuncts.push(low.iff(&high));
        }
        Ok(Bool::and(&conjuncts))
    }
}

impl_simple_as_inference_constraint!(VariableInSpaceBinding);
