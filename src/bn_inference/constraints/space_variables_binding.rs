use crate::bn_inference::constraints::{check_space_exists, check_variable_exists};
use crate::bn_inference::impl_simple_as_inference_constraint;
use crate::bn_inference::{Encoder, InferenceProblem, SimpleInferenceConstraint, SpaceLiteral};
use anyhow::Error;
use biodivine_lib_param_bn::VariableId;
use std::collections::{BTreeMap, BTreeSet};
use z3::ast::Bool;

/// Constrains selected variables of a [`crate::bn_inference::Space`], each according to one or
/// more allowed literals. Multiple literals of one variable are combined with disjunction. The
/// other variables of the space (not bound) are not constrained.
///
/// Currently, only Boolean literals are supported:
///
/// - `0` fixes both bounds to zero (`low = high = 0`).
/// - `1` fixes both bounds to one (`low = high = 1`).
/// - `*` fixes the bounds to span both values (`low = 0`, `high = 1`).
///
/// This constraint also implicitly enforces that `low <= high` for every bound variable (no
/// literal allows the "empty" value `low > high`).
///
/// **Boolean only:** the bound atoms are `Bool` (`ProblemEncoder::prepare` rejects a problem
/// with spaces and multivalued variables).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SpaceVariablesBinding {
    space: String,
    /// The allowed literals of each bound variable.
    allowed_values: BTreeMap<VariableId, BTreeSet<SpaceLiteral>>,
}

impl SpaceVariablesBinding {
    pub fn new(space: &str, allowed_values: BTreeMap<VariableId, BTreeSet<SpaceLiteral>>) -> Self {
        SpaceVariablesBinding {
            space: space.to_string(),
            allowed_values,
        }
    }

    /// The name of the bound space.
    pub fn space(&self) -> &str {
        &self.space
    }

    /// The allowed literals of each bound variable.
    pub fn allowed_values(&self) -> &BTreeMap<VariableId, BTreeSet<SpaceLiteral>> {
        &self.allowed_values
    }
}

impl SimpleInferenceConstraint for SpaceVariablesBinding {
    /// Checks that the space and the variables exist, that at least one variable is bound, and
    /// that every bound variable has at least one allowed literal.
    fn validate(&self, problem: &InferenceProblem) -> Result<(), Error> {
        check_space_exists(problem, &self.space)?;
        if self.allowed_values.is_empty() {
            anyhow::bail!(
                "The binding of space `{}` affects no variables.",
                self.space
            );
        }
        for (variable, literals) in &self.allowed_values {
            let data = check_variable_exists(problem, *variable)?;
            if literals.is_empty() {
                anyhow::bail!(
                    "Variable `{}` has no allowed values in the binding of space `{}`.",
                    data.name,
                    self.space
                );
            }
        }
        Ok(())
    }

    /// Create an assertion for all bound variables of the space: for each of them, the
    /// disjunction of its allowed literals (in closed form).
    fn mk_assertion(&self, encoder: &dyn Encoder) -> Result<Bool, Error> {
        let space = encoder
            .problem()
            .get_space(&self.space)
            .expect("Correctness violation: Space does not exist.");

        let variable_assertions = self
            .allowed_values
            .iter()
            .map(|(variable, literals)| {
                // We can use `Bool` atoms because spaces do not support `Int` variables.
                let bound = |state: &str| {
                    encoder
                        .state_atom(state, *variable)
                        .as_bool()
                        .expect("Correctness violation: Space atoms must be `Bool`.")
                        .clone()
                };
                let (low, high) = (bound(space.low()), bound(space.high()));
                let allowed = [SpaceLiteral::Zero, SpaceLiteral::One, SpaceLiteral::Any]
                    .map(|literal| literals.contains(&literal));

                match allowed {
                    // [low, high] = [0, 0]
                    [true, false, false] => Bool::and(&[low.not(), high.not()]),
                    // [low, high] = [1, 1]
                    [false, true, false] => Bool::and(&[low, high]),
                    // [low, high] = [0, 1]
                    [false, false, true] => Bool::and(&[low.not(), high]),
                    // [low, high] = [0, ?]
                    [true, false, true] => low.not(),
                    // [low, high] = [?, 1]
                    [false, true, true] => high,
                    // [low, high] = [0, 0] | [1, 1]
                    [true, true, false] => low.iff(high),
                    // low <= high
                    [true, true, true] => low.implies(high),
                    [false, false, false] => {
                        unreachable!("Correctness violation: Validation rejects an empty set.")
                    }
                }
            })
            .collect::<Vec<_>>();
        Ok(Bool::and(&variable_assertions))
    }
}

impl_simple_as_inference_constraint!(SpaceVariablesBinding);
