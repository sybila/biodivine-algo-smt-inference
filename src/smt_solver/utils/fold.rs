//! Boolean connectives folded on constants. Z3 does not simplify a term when it builds it, so
//! `Bool::as_bool` only recognizes a constant that was built as one (not `!true` or `x & false`).

use z3::ast::Bool;

/// The negation of `literal`, folded to a constant if `literal` is one.
pub fn fold_not(literal: &Bool) -> Bool {
    match literal.as_bool() {
        Some(value) => Bool::from_bool(!value),
        None => literal.not(),
    }
}

/// `left & right`, folded if either of them is a constant.
pub fn fold_and(left: &Bool, right: &Bool) -> Bool {
    match (left.as_bool(), right.as_bool()) {
        (Some(false), _) | (_, Some(false)) => Bool::from_bool(false),
        (Some(true), _) => right.clone(),
        (_, Some(true)) => left.clone(),
        (None, None) => Bool::and(&[left, right]),
    }
}

/// `left | right`, folded if either of them is a constant.
pub fn fold_or(left: &Bool, right: &Bool) -> Bool {
    match (left.as_bool(), right.as_bool()) {
        (Some(true), _) | (_, Some(true)) => Bool::from_bool(true),
        (Some(false), _) => right.clone(),
        (_, Some(false)) => left.clone(),
        (None, None) => Bool::or(&[left, right]),
    }
}
