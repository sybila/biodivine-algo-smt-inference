use crate::bn_inference::constraints::{ConstraintStrings, check_variable_domain};
use crate::bn_inference::constraints::{check_state_exists, check_variable_exists};
use crate::bn_inference::impl_simple_as_inference_constraint;
use crate::bn_inference::{Encoder, InferenceProblem, SimpleInferenceConstraint};
use crate::smt_solver::{AstType, TypedAst};
use anyhow::anyhow;
use biodivine_lib_param_bn::VariableId;
use std::fmt::{Debug, Display, Formatter};
use z3::ast::{Ast, Bool, Int};

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ComparedValue {
    Constant(u32),
    VariableInState(String, VariableId),
    UpdateFunctionOutputInState(String, VariableId),
}

impl ComparedValue {
    /// Check that this value can be safely evaluated in the context of the given `problem`.
    pub fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        match self {
            ComparedValue::Constant(_) => Ok(()),
            ComparedValue::VariableInState(state, variable) => {
                check_state_exists(problem, state)?;
                check_variable_exists(problem, *variable)?;
                Ok(())
            }
            ComparedValue::UpdateFunctionOutputInState(state, variable) => {
                check_state_exists(problem, state)?;
                check_variable_exists(problem, *variable)?;
                Ok(())
            }
        }
    }

    pub fn as_constant(&self) -> Option<u32> {
        match self {
            ComparedValue::Constant(value) => Some(*value),
            _ => None,
        }
    }

    pub fn as_variable(&self) -> Option<VariableId> {
        match self {
            ComparedValue::Constant(_) => None,
            ComparedValue::VariableInState(_, var) => Some(*var),
            ComparedValue::UpdateFunctionOutputInState(_, var) => Some(*var),
        }
    }

    /// Get the underlying type of this value.
    pub fn get_ast_type(&self, problem: &InferenceProblem) -> AstType {
        match self {
            ComparedValue::Constant(value) => {
                if *value <= 1 {
                    AstType::Bool
                } else {
                    AstType::Int
                }
            }
            ComparedValue::VariableInState(_, variable) => problem[*variable].ast_type(),
            ComparedValue::UpdateFunctionOutputInState(_, variable) => {
                problem[*variable].ast_type()
            }
        }
    }

    /// Create a [`TypedAst`] representing this value, automatically converting Boolean constants
    /// to integers if necessary, but otherwise preserving type safety.
    pub fn as_ast(
        &self,
        encoder: &dyn Encoder,
        my_type: AstType,
        other_type: AstType,
    ) -> Result<TypedAst, anyhow::Error> {
        match self {
            ComparedValue::Constant(value) => {
                // If either value is int, "up-cast" to int, otherwise stay bool.
                // If there is still a type mismatch, it will be caught by the comparison operators.
                if my_type == AstType::Int || other_type == AstType::Int {
                    Ok(Int::from_u64(u64::from(*value)).into())
                } else {
                    assert!(my_type == AstType::Bool && other_type == AstType::Bool);
                    Ok(Bool::from_bool(*value == 1).into())
                }
            }
            ComparedValue::VariableInState(state, variable) => {
                Ok(encoder.state_atom(state, *variable).clone())
            }
            ComparedValue::UpdateFunctionOutputInState(state, variable) => {
                if my_type != other_type {
                    anyhow::bail!(
                        "Invalid comparison: `{self}` has type `{my_type}`, but need to be `{other_type}`."
                    );
                }
                let args = encoder.problem()[*variable]
                    .regulators_iter()
                    .map(|regulator| encoder.state_atom(state, regulator).clone())
                    .collect::<Vec<_>>();
                Ok(encoder.mk_update_function_call(*variable, &args))
            }
        }
    }
}

impl Display for ComparedValue {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            ComparedValue::Constant(constant) => write!(f, "{constant}"),
            ComparedValue::VariableInState(state, variable) => {
                write!(f, "{state}/{variable:?}")
            }
            ComparedValue::UpdateFunctionOutputInState(state, variable) => {
                write!(f, "${variable:?}/{state}")
            }
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub enum CmpOp {
    Less,
    LessEqual,
    Equal,
    NotEqual,
    GreaterEqual,
    Greater,
}

impl Display for CmpOp {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            CmpOp::Less => write!(f, "<"),
            CmpOp::LessEqual => write!(f, "<="),
            CmpOp::Equal => write!(f, "=="),
            CmpOp::NotEqual => write!(f, "!="),
            CmpOp::GreaterEqual => write!(f, ">="),
            CmpOp::Greater => write!(f, ">"),
        }
    }
}

impl CmpOp {
    pub fn read_from_key(key: &str) -> Result<CmpOp, anyhow::Error> {
        match key {
            ConstraintStrings::LESS => Ok(CmpOp::Less),
            ConstraintStrings::LESS_EQUAL => Ok(CmpOp::LessEqual),
            ConstraintStrings::EQUAL => Ok(CmpOp::Equal),
            ConstraintStrings::NOT_EQUAL => Ok(CmpOp::NotEqual),
            ConstraintStrings::GREATER => Ok(CmpOp::Greater),
            ConstraintStrings::GREATER_EQUAL => Ok(CmpOp::GreaterEqual),
            _ => Err(anyhow!("Invalid comparison: `{}`", key)),
        }
    }
}

#[derive(PartialEq, Eq, Clone, Hash)]
pub struct ValueComparison {
    pub left: ComparedValue,
    pub right: ComparedValue,
    pub op: CmpOp,
}

impl Debug for ValueComparison {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "ValueComparison({}, {}, {})",
            self.left, self.op, self.right
        )
    }
}

impl ValueComparison {
    pub fn new(left: ComparedValue, op: CmpOp, right: ComparedValue) -> Self {
        ValueComparison { left, op, right }
    }

    /// Create a [`ValueComparison`] asserting that `variable == value` in a specific `state`.
    pub fn variable_assignment(state: &str, variable: VariableId, value: u32) -> Self {
        ValueComparison {
            left: ComparedValue::VariableInState(state.to_string(), variable),
            op: CmpOp::Equal,
            right: ComparedValue::Constant(value),
        }
    }

    /// If this value comparison corresponds to `state/var = const`, return the assignment
    /// as a tuple. This can be used for value propagation.
    ///
    /// TODO:
    ///     Currently, this is the only supported format for assignments. In the future, we could
    ///     expand this to (a) include the symmetric form; (b) do some additional value propagation.
    ///     For example, if a variable is Boolean, then `state1/var < state2/var` implies that
    ///     `state1/var = 0` and `state2/var = 1`. And so on...
    pub fn as_assignment(&self) -> Option<(String, VariableId, u32)> {
        let ComparedValue::VariableInState(state, variable) = &self.left else {
            return None;
        };
        let ComparedValue::Constant(value) = &self.right else {
            return None;
        };
        if self.op != CmpOp::Equal {
            return None;
        };

        Some((state.clone(), *variable, *value))
    }

    /// Whether an operand is an update function output (`$<variable>/<state>`): the only part of a
    /// value comparison that is affected by a perturbation.
    pub fn reads_update_function(&self) -> bool {
        [&self.left, &self.right]
            .into_iter()
            .any(|it| matches!(it, ComparedValue::UpdateFunctionOutputInState(..)))
    }
}

impl SimpleInferenceConstraint for ValueComparison {
    fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        // Check that the variables and states exist:
        self.left.validate(problem)?;
        self.right.validate(problem)?;
        // Check that comparisons all fall within the correct domain:
        if let (Some(variable), Some(constant)) =
            (self.left.as_variable(), self.right.as_constant())
        {
            check_variable_domain(problem, variable, constant)?;
        }
        if let (Some(constant), Some(variable)) =
            (self.left.as_constant(), self.right.as_variable())
        {
            check_variable_domain(problem, variable, constant)?;
        }
        Ok(())
    }

    fn mk_assertion(&self, encoder: &dyn Encoder) -> Result<Bool, anyhow::Error> {
        let left_type = self.left.get_ast_type(encoder.problem());
        let right_type = self.right.get_ast_type(encoder.problem());

        let left_ast = self.left.as_ast(encoder, left_type, right_type)?;
        let right_ast = self.right.as_ast(encoder, right_type, left_type)?;

        Ok(match self.op {
            CmpOp::Less => left_ast.lt(&right_ast),
            CmpOp::LessEqual => left_ast.le(&right_ast),
            CmpOp::Equal => left_ast.eq(&right_ast),
            CmpOp::NotEqual => Ok(left_ast.eq(&right_ast)?.not()),
            CmpOp::GreaterEqual => right_ast.le(&left_ast),
            CmpOp::Greater => right_ast.lt(&left_ast),
        }?
        .simplify())
    }
}

// TODO: Stand-in for `#[derive(SimpleInferenceConstraint)]` that targets this module.
impl_simple_as_inference_constraint!(ValueComparison);
