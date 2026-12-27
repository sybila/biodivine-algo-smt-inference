//! Extreme points of a Boolean box when some arguments are known to be monotone.
//!
//! If a Boolean function is positive (negative) monotone in an argument, its value over an
//! argument interval is bounded by the lower (upper) bound at the minimum and by the upper
//! (lower) bound at the maximum. This module computes those opposite extreme input vectors and
//! enumerates the boundary values of arguments without a known monotonicity.

use super::Monotonicity;
use std::collections::BTreeMap;
use z3::ast::Bool;

/// The opposite extreme input vectors of a Boolean box for one assignment of the boundary
/// values of its non-monotonic arguments.
///
/// `minimum` uses the lower bound of positive monotone arguments and the upper bound of negative
/// ones; `maximum` is the mirror image. A non-monotonic argument takes the same chosen boundary
/// value in both vectors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BooleanBoxExtremes {
    pub minimum: Vec<Bool>,
    pub maximum: Vec<Bool>,
}

/// Whether argument `index` is declared monotone in `monotone_arguments`.
pub fn is_monotone_argument(
    monotone_arguments: &BTreeMap<usize, Monotonicity>,
    index: usize,
) -> bool {
    monotone_arguments.contains_key(&index)
}

/// The number of arguments of an `arity`-argument Boolean box that are not declared monotone.
///
/// With no declared monotone arguments this is `arity`.
pub fn non_monotone_arity(
    arity: usize,
    monotone_arguments: &BTreeMap<usize, Monotonicity>,
) -> usize {
    (0..arity)
        .filter(|index| !is_monotone_argument(monotone_arguments, *index))
        .count()
}

/// Enumerate the extreme points of a Boolean box `args` (a `(low, high)` interval per argument)
/// for every boundary assignment of its non-monotonic arguments.
///
/// A non-monotonic argument takes each boundary value `low` and `high` (deduplicated when they
/// are syntactically equal). For every combination of these boundary values, the result contains
/// the minimum and maximum vectors over the monotone arguments.
///
/// # Panics
///
/// Panics if `monotone_arguments` contains an index that is not an argument of the box.
pub fn boolean_box_extremes(
    args: &[(Bool, Bool)],
    monotone_arguments: &BTreeMap<usize, Monotonicity>,
) -> Vec<BooleanBoxExtremes> {
    let arity = args.len();
    assert!(
        monotone_arguments.keys().all(|index| *index < arity),
        "Precondition violation: Monotone argument index out of range."
    );

    let non_monotone_indices = (0..arity)
        .filter(|index| !is_monotone_argument(monotone_arguments, *index))
        .collect::<Vec<_>>();

    // The Cartesian product of the boundary values of the non-monotonic arguments.
    let mut boundary_assignments: Vec<Vec<Bool>> = vec![Vec::new()];
    for index in &non_monotone_indices {
        let (low, high) = &args[*index];
        let choices = if low == high {
            vec![low.clone()]
        } else {
            vec![low.clone(), high.clone()]
        };
        let mut next = Vec::with_capacity(boundary_assignments.len() * choices.len());
        for assignment in &boundary_assignments {
            for choice in &choices {
                let mut extended = assignment.clone();
                extended.push(choice.clone());
                next.push(extended);
            }
        }
        boundary_assignments = next;
    }

    boundary_assignments
        .into_iter()
        .map(|boundary_assignment| {
            let mut boundary_values = boundary_assignment.into_iter();
            let mut minimum = Vec::with_capacity(arity);
            let mut maximum = Vec::with_capacity(arity);
            for (index, (low, high)) in args.iter().enumerate() {
                match monotone_arguments.get(&index) {
                    Some(Monotonicity::Positive) => {
                        minimum.push(low.clone());
                        maximum.push(high.clone());
                    }
                    Some(Monotonicity::Negative) => {
                        minimum.push(high.clone());
                        maximum.push(low.clone());
                    }
                    None => {
                        let value = boundary_values
                            .next()
                            .expect("Correctness violation: Missing non-monotone boundary value.");
                        minimum.push(value.clone());
                        maximum.push(value);
                    }
                }
            }
            BooleanBoxExtremes { minimum, maximum }
        })
        .collect()
}
