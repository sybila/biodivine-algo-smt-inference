//! The comparison annotations `comparison : <op> : <left> : <right> :`, read in one place.
//!
//! Each operand is parsed on its own ([`Operand`]): a *constant* (a number, `*`, or a set `{...}`)
//! has no meaning by itself, a *symbolic* operand refers to some component of the problem. The
//! operator and the operand kinds decide the constraint:
//!
//! | operator | left | right | constraint |
//! |---|---|---|---|
//! | `equal`, `not_equal`, `less`, `less_equal`, `greater`, `greater_equal` | a value | a value | [`ValueComparison`] |
//! | `in`, `equal`, `not_equal` | a variable in a space | space values | [`VariableInSpaceBinding`] |
//! | `equal`, `not_equal` | an update function output on a space | `0` or `1` | [`UpdateFunctionOnSpace`] |
//!
//! Two kinds of values appear:
//! - A *value* is one number: a number constant, a variable's value in a state (`s/x`), or an
//!   update function output (`$x/s`).
//! - A *space value* is what a variable in a space (`#ts/x`) has: `0`, `1`, or `*`, the intervals
//!   `[0, 0]`, `[1, 1]`, and `[0, 1]` of its Boolean values.
//!
//! A constant is read through the symbolic operand: as a value, or as space values next to a
//! variable in a space. There, `in` takes one or a non-empty set (`{0, *}`), `equal` one, and
//! `not_equal` one (allowing the other two). Every other combination is rejected. Lines that bind
//! the same variable must all hold.
//!
//! An update function output on a space (`$v/#c`) is `f_v` on every input in `c`; it takes only a
//! constant on the right and is always hard (a `weight` or `priority_class` is an error for now).

use crate::bn_inference::constraints::{
    CmpOp, ComparedValue, ConstraintStrings, SoftConstraint, UpdateFunctionOnSpace,
    ValueComparison, VariableInSpaceBinding, sorted_map,
};
use crate::bn_inference::{DynInferenceConstraint, InferenceProblem, SpaceValue};
use anyhow::{Error, anyhow, bail};
use biodivine_lib_param_bn::{BooleanNetwork, ModelAnnotation, VariableId};
use std::collections::BTreeSet;

/// The operator of a comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operator {
    /// `in`: membership in a set.
    In,
    /// `equal`, `not_equal`, `less`, `less_equal`, `greater`, or `greater_equal`.
    Cmp(CmpOp),
}

/// An operand without a meaning of its own, read through the other (symbolic) operand.
#[derive(Clone, Debug, PartialEq, Eq)]
enum ConstantOperand {
    /// A value, or a space value shorthand (`0`, `1`).
    Number(u32),
    /// The space value shorthand `*`.
    Star,
    /// A set `{...}` of space value shorthands, unparsed.
    Set(Vec<String>),
}

/// An operand that refers to a variable in a state or in a space.
#[derive(Clone, Debug, PartialEq, Eq)]
enum SymbolicOperand {
    /// `<state>/<variable>`: a value.
    VariableInState(String, VariableId),
    /// `$<variable>/<state>`: a value.
    UpdateFunctionOutputInState(String, VariableId),
    /// `#<space>/<variable>`: a space value.
    VariableInSpace(String, VariableId),
    /// `$<variable>/#<space>`: the update function on every input in the space.
    UpdateFunctionOutputOnSpace(String, VariableId),
}

/// One operand of a comparison.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Operand {
    Constant(ConstantOperand),
    Symbolic(SymbolicOperand),
}

/// A comparison read from the annotations - either a simple value comparison,
/// or a space binding of a variable in a space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParsedComparison {
    /// A comparison of two values.
    Value(ValueComparison),
    /// A binding of a variable in a space to space values.
    VariableInSpaceBinding(VariableInSpaceBinding),
    /// A constant output of an update function on a whole space.
    UpdateFunctionOnSpace(UpdateFunctionOnSpace),
}

/// Read all comparisons, each with its metadata (e.g., a `weight`, nested under the right operand).
///
/// Rejected, with the line in the message: an incomplete line, an unknown operator, operand, or
/// variable, an invalid space value, and any combination outside the module's table. Undeclared
/// states and spaces fail later, in validation.
pub fn read_comparisons<'a>(
    psbn: &BooleanNetwork,
    annotation: &'a ModelAnnotation,
) -> Result<Vec<(ParsedComparison, &'a ModelAnnotation)>, Error> {
    let mut result = Vec::new();
    let Some(comparisons) = annotation.get_child(&[ConstraintStrings::COMPARISON]) else {
        return Ok(result);
    };
    // A line that stops early leaves its last part (`rest`) as the value of a node. If `rest`
    // still contains `:`, the line was not split at an operand without backticks (e.g. `s/a`,
    // `*`), otherwise the line itself ends too early.
    let incomplete = |prefix: &str, rest: Option<&String>| {
        let rest = rest
            .and_then(|it| it.lines().next())
            .unwrap_or_default()
            .trim();
        if let Some((operand, _)) = rest.split_once(':') {
            let operand = operand.trim();
            anyhow!("`{prefix} : {rest}`: operand `{operand}` must be enclosed in backticks")
        } else {
            let line = [prefix, rest.trim_matches('`')].join(" : ");
            let line = line.trim_end_matches(" : ");
            anyhow!("`{line}` is incomplete; expected `comparison : <op> : <left> : <right> :`")
        }
    };

    if let Some(value) = comparisons.value() {
        return Err(incomplete("comparison", Some(value)));
    }

    for (op_key, lefts) in sorted_map(comparisons.children()) {
        let op = Operator::read(op_key)?;
        if let Some(value) = lefts.value() {
            return Err(incomplete(&format!("comparison : {op_key}"), Some(value)));
        }
        for (left_key, rights) in sorted_map(lefts.children()) {
            if rights.value().is_some() || rights.children().is_empty() {
                let prefix = format!("comparison : {op_key} : {left_key}");
                return Err(incomplete(&prefix, rights.value()));
            }
            let left = Operand::read(left_key, psbn)
                .map_err(|err| anyhow!("`comparison : {op_key} : {left_key}`: {err}"))?;
            for (right_key, metadata) in sorted_map(rights.children()) {
                let line = || format!("comparison : {op_key} : {left_key} : {right_key}");
                let comparison = Operand::read(right_key, psbn)
                    .and_then(|right| ParsedComparison::new(op, op_key, left.clone(), right))
                    .map_err(|err| anyhow!("`{}`: {err}", line()))?;
                // Always hard, so metadata would be silently dropped otherwise.
                if matches!(comparison, ParsedComparison::UpdateFunctionOnSpace(_))
                    && SoftConstraint::read_metadata(metadata)?.is_some()
                {
                    bail!(
                        "`{}`: an update function on a space is always hard (no `weight` or `priority_class`)",
                        line()
                    );
                }
                result.push((comparison, metadata));
            }
        }
    }
    Ok(result)
}

impl ParsedComparison {
    /// The constraint of `op` (written `op_key`) on `left` and `right`, by the module's table.
    fn new(op: Operator, op_key: &str, left: Operand, right: Operand) -> Result<Self, Error> {
        use Operand::{Constant, Symbolic};
        match (op, left, right) {
            (Operator::Cmp(op), left, right) if left.is_value() && right.is_value() => {
                let (left, right) = (left.into_compared_value(), right.into_compared_value());
                Ok(Self::Value(ValueComparison::new(left, op, right)))
            }
            (op, Symbolic(SymbolicOperand::VariableInSpace(space, variable)), Constant(right))
                if matches!(
                    op,
                    Operator::In | Operator::Cmp(CmpOp::Equal | CmpOp::NotEqual)
                ) =>
            {
                let space_values = match op {
                    Operator::In => right.as_space_values()?,
                    Operator::Cmp(CmpOp::Equal) => BTreeSet::from([right.as_space_value()?]),
                    _ => {
                        let excluded = right.as_space_value()?;
                        [SpaceValue::Zero, SpaceValue::One, SpaceValue::Any]
                            .into_iter()
                            .filter(|it| *it != excluded)
                            .collect()
                    }
                };
                Ok(Self::VariableInSpaceBinding(VariableInSpaceBinding::new(
                    &space,
                    variable,
                    space_values,
                )))
            }
            (
                Operator::Cmp(op @ (CmpOp::Equal | CmpOp::NotEqual)),
                Symbolic(SymbolicOperand::UpdateFunctionOutputOnSpace(space, variable)),
                Constant(ConstantOperand::Number(number)),
            ) => {
                let output = match number {
                    0 => false,
                    1 => true,
                    _ => bail!("`{number}` is not a Boolean output (`0` or `1`)"),
                };
                let output = if op == CmpOp::Equal { output } else { !output };
                Ok(Self::UpdateFunctionOnSpace(UpdateFunctionOnSpace::new(
                    &space, variable, output,
                )))
            }
            (_, left, right) => {
                let left_only = |it: &Operand| {
                    matches!(
                        it,
                        Symbolic(
                            SymbolicOperand::VariableInSpace(..)
                                | SymbolicOperand::UpdateFunctionOutputOnSpace(..)
                        )
                    )
                };
                let hint = if left_only(&right) && !left_only(&left) {
                    "; a variable in a space or an update function output on a space must be the left operand"
                } else {
                    ""
                };
                bail!(
                    "cannot compare {} with {} using `{op_key}`{hint}",
                    left.kind(),
                    right.kind()
                )
            }
        }
    }

    /// Whether the comparison reads an update function (`$<variable>/<state>`): the only part a
    /// perturbation can affect.
    pub fn reads_update_function(&self) -> bool {
        match self {
            Self::Value(c) => c.reads_update_function(),
            Self::VariableInSpaceBinding(_) => false,
            Self::UpdateFunctionOnSpace(_) => true,
        }
    }

    /// The comparison with variable names, for logging messages, e.g. `` `s/a == 1` ``
    /// or `` `#ts/a in {0, *}` ``.
    pub fn describe(&self, problem: &InferenceProblem) -> String {
        let name = |variable: VariableId| problem[variable].name.as_str();
        let value = |value: &ComparedValue| match value {
            ComparedValue::Constant(constant) => constant.to_string(),
            ComparedValue::VariableInState(state, variable) => {
                format!("{state}/{}", name(*variable))
            }
            ComparedValue::UpdateFunctionOutputInState(state, variable) => {
                format!("${}/{state}", name(*variable))
            }
        };
        match self {
            Self::Value(c) => format!("`{} {} {}`", value(&c.left), c.op, value(&c.right)),
            Self::VariableInSpaceBinding(c) => {
                let values = Vec::from_iter(c.values().iter().map(ToString::to_string));
                format!(
                    "`#{}/{} in {{{}}}`",
                    c.space(),
                    name(c.variable()),
                    values.join(", ")
                )
            }
            Self::UpdateFunctionOnSpace(c) => {
                let output = u8::from(c.output());
                format!("`${}/#{} == {output}`", name(c.variable()), c.space())
            }
        }
    }

    /// The constraint, soft if `with_weights` and `metadata` has a `weight` or `priority_class`.
    pub fn into_constraint(
        self,
        metadata: &ModelAnnotation,
        with_weights: bool,
    ) -> Result<DynInferenceConstraint, Error> {
        Ok(match (self, with_weights) {
            (Self::Value(c), true) => SoftConstraint::wrap_if_soft(c, metadata)?,
            (Self::Value(c), false) => Box::new(c),
            (Self::VariableInSpaceBinding(c), true) => SoftConstraint::wrap_if_soft(c, metadata)?,
            (Self::VariableInSpaceBinding(c), false) => Box::new(c),
            // Always hard (`read_comparisons` rejects metadata on it).
            (Self::UpdateFunctionOnSpace(c), _) => Box::new(c),
        })
    }
}

impl Operator {
    fn read(key: &str) -> Result<Self, Error> {
        if key == ConstraintStrings::IN {
            return Ok(Operator::In);
        }
        CmpOp::read_from_key(key).map(Operator::Cmp).map_err(|_| {
            anyhow!(
                "`comparison : {key}` has an unknown operator; expected `in`, `equal`, `not_equal`, `less`, `less_equal`, `greater`, or `greater_equal`"
            )
        })
    }
}

impl Operand {
    /// Parse an operand (see [`ConstantOperand`] and [`SymbolicOperand`]).
    fn read(key: &str, psbn: &BooleanNetwork) -> Result<Self, Error> {
        let key = key.trim();
        let variable = |name: &str| {
            psbn.as_graph()
                .find_variable(name)
                .ok_or_else(|| anyhow!("unknown variable `{name}` in `{key}`"))
        };
        if let Some(set) = key.strip_prefix('{').and_then(|it| it.strip_suffix('}')) {
            let elements = if set.trim().is_empty() {
                Vec::new()
            } else {
                set.split(',').map(|it| it.trim().to_string()).collect()
            };
            return Ok(Self::Constant(ConstantOperand::Set(elements)));
        }
        if key == "*" {
            return Ok(Self::Constant(ConstantOperand::Star));
        }
        if let Ok(number) = key.parse::<u32>() {
            return Ok(Self::Constant(ConstantOperand::Number(number)));
        }
        let symbolic = if let Some(rest) = key.strip_prefix('#') {
            let Some((space, name)) = rest.split_once('/') else {
                bail!("`{key}` is not a variable in a space `#<space>/<variable>`");
            };
            SymbolicOperand::VariableInSpace(space.to_string(), variable(name)?)
        } else if let Some(rest) = key.strip_prefix('$') {
            let Some((name, state)) = rest.split_once('/') else {
                bail!("`{key}` is not an update function output `$<variable>/<state>`");
            };
            match state.strip_prefix('#') {
                Some(space) => {
                    SymbolicOperand::UpdateFunctionOutputOnSpace(space.to_string(), variable(name)?)
                }
                None => {
                    SymbolicOperand::UpdateFunctionOutputInState(state.to_string(), variable(name)?)
                }
            }
        } else if let Some((state, name)) = key.split_once('/') {
            SymbolicOperand::VariableInState(state.to_string(), variable(name)?)
        } else {
            bail!(
                "`{key}` is not an operand; expected a number, `*`, a set `{{...}}`, `<state>/<variable>`, `$<variable>/<state>`, or `#<space>/<variable>`"
            );
        };
        Ok(Self::Symbolic(symbolic))
    }

    /// Whether this is a value: a number, `<state>/<variable>`, or `$<variable>/<state>`.
    fn is_value(&self) -> bool {
        matches!(
            self,
            Self::Constant(ConstantOperand::Number(_))
                | Self::Symbolic(
                    SymbolicOperand::VariableInState(..)
                        | SymbolicOperand::UpdateFunctionOutputInState(..)
                )
        )
    }

    /// This value as a [`ComparedValue`]; panics if it is not one ([`Self::is_value`]).
    fn into_compared_value(self) -> ComparedValue {
        match self {
            Self::Constant(ConstantOperand::Number(number)) => ComparedValue::Constant(number),
            Self::Symbolic(SymbolicOperand::VariableInState(state, variable)) => {
                ComparedValue::VariableInState(state, variable)
            }
            Self::Symbolic(SymbolicOperand::UpdateFunctionOutputInState(state, variable)) => {
                ComparedValue::UpdateFunctionOutputInState(state, variable)
            }
            _ => unreachable!("Correctness violation: The operand is not a value."),
        }
    }

    /// The kind of this operand, for messages.
    fn kind(&self) -> &'static str {
        match self {
            Self::Constant(ConstantOperand::Number(_)) => "a number",
            Self::Constant(ConstantOperand::Star) => "`*`",
            Self::Constant(ConstantOperand::Set(_)) => "a set",
            Self::Symbolic(SymbolicOperand::VariableInState(..)) => "a variable in a state",
            Self::Symbolic(SymbolicOperand::UpdateFunctionOutputInState(..)) => {
                "an update function output"
            }
            Self::Symbolic(SymbolicOperand::VariableInSpace(..)) => "a variable in a space",
            Self::Symbolic(SymbolicOperand::UpdateFunctionOutputOnSpace(..)) => {
                "an update function output on a space"
            }
        }
    }
}

impl ConstantOperand {
    /// This constant as one space value: `0` (`[0, 0]`), `1` (`[1, 1]`), or `*` (`[0, 1]`).
    /// **Boolean only.**
    fn as_space_value(&self) -> Result<SpaceValue, Error> {
        match self {
            Self::Number(0) => Ok(SpaceValue::Zero),
            Self::Number(1) => Ok(SpaceValue::One),
            Self::Star => Ok(SpaceValue::Any),
            Self::Number(number) => {
                bail!("`{number}` is not a space value (`0`, `1`, or `*`)")
            }
            Self::Set(_) => bail!("expected one space value, not a set"),
        }
    }

    /// This constant as space values: one, or a non-empty set.
    fn as_space_values(&self) -> Result<BTreeSet<SpaceValue>, Error> {
        match self {
            Self::Set(elements) if elements.is_empty() => {
                bail!("an empty set of space values is not allowed")
            }
            Self::Set(elements) => elements.iter().map(|it| it.parse()).collect(),
            single => Ok(BTreeSet::from([single.as_space_value()?])),
        }
    }
}
