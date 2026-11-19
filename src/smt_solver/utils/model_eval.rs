//! Evaluation of formulas and function applications in a model, and the lookup tables of
//! evaluated applications and specifications used by the lazy extensions.

use super::TypedAst;
use crate::smt_solver::{FnSpec, FunctionData};
use linked_hash_set::LinkedHashSet;
use std::collections::BTreeMap;
use z3::Model;
use z3::ast::Bool;

/// The value of the Boolean `formula` in `model` (with model completion).
///
/// # Panics
///
/// Fails if `formula` does not evaluate to a Boolean constant (it is from another context).
pub fn model_eval_bool(formula: &Bool, model: &Model) -> bool {
    model
        .eval(formula, true)
        .and_then(|it| it.as_bool())
        .expect("Correctness violation: Formula does not evaluate to a Boolean.")
}

/// Assume the given expression is a function application with `Int`/`Bool` arguments.
/// Evaluate the arguments of this function application and the function itself.
///
/// # Panics
///
/// Fails if the arguments of the expression are not correctly typed or if they do not
/// evaluate to constant values.
pub fn model_eval_int_function(expr: &TypedAst, model: &Model) -> (Vec<u32>, u32) {
    let args = expr
        .typed_children()
        .expect("Precondition violation: Invalid child expressions.")
        .iter()
        .map(|child| {
            child
                .eval_as_constant(model)
                .expect("Precondition violation: Argument AST does not evaluate to a constant.")
        })
        .collect::<Vec<_>>();

    let output = expr
        .eval_as_constant(model)
        .expect("Precondition violation: AST does not evaluate to a constant.");
    (args, output)
}

/// Maps evaluated output values to the corresponding evaluated input vectors and function
/// applications that produce that input-output combination.
///
/// The outer mapping from output values is useful for quickly checking for violated lemmas (not
/// having to compare all pairs of function applications but only the ones whose output can conflict).
///
/// The inner mapping from input values is useful for not having to compare all pairs of arguments
/// but only the rows that they evaluate to (we only have to enumerate the application pairs that
/// actually need a lemma built).
pub type EvaluatedAppTable = BTreeMap<u32, BTreeMap<Vec<u32>, Vec<TypedAst>>>;

/// Build an [`EvaluatedAppTable`] which holds the evaluated arguments and their output for each
/// of the `applications` in `model` (see [`model_eval_int_function`]).
///
/// The lazy extensions use it as a lookup table to quickly check for violated lemmas (not having
/// to compare all pairs of function applications explicitly).
pub fn build_app_table(applications: &LinkedHashSet<TypedAst>, model: &Model) -> EvaluatedAppTable {
    let mut table = EvaluatedAppTable::new();
    for app in applications {
        let (args, output) = model_eval_int_function(app, model);
        let output_grouped_rows = table.entry(output).or_default();
        let row_applications = output_grouped_rows.entry(args).or_default();
        row_applications.push(app.clone());
    }
    table
}

/// Maps evaluated output bounds to the corresponding evaluated input bounds and function-space
/// specifications (`up` / `down` variants) that produce that input-output combination.
///
/// The reason for the mapping structure is to avoid unnecessary comparisons when looking for violated
/// lemmas (similar to the one given for the [`EvaluatedAppTable`]).
pub type EvaluatedSpecTable<'a> = BTreeMap<(u32, u32), BTreeMap<Vec<(u32, u32)>, Vec<&'a FnSpec>>>;

/// Build a table which holds the evaluated input and output bounds of the `up` / `down` variants
/// of each specification of `function`.
///
/// The lazy trap-space extension uses it as a lookup table to quickly check for violated lemmas
/// (not having to compare all pairs of function applications and specifications explicitly).
/// Full-range outputs `[0, 1]` cannot be violated or conflict and are ignored. The output of `up`
/// is `[out.low, 1]` and of `down` `[0, out.high]`, so only `up` variants can be `(1, 1)` and
/// only `down` variants `(0, 0)`.
pub fn build_spec_table<'a>(function: &'a FunctionData, model: &Model) -> EvaluatedSpecTable<'a> {
    let mut table = EvaluatedSpecTable::new();
    for spec in function.specifications() {
        for fn_spec in [spec.up(), spec.down()] {
            let (low, high) = fn_spec.eval_output(model);
            let output = (u32::from(low), u32::from(high));
            if output == (0, 1) {
                continue;
            }

            let input = fn_spec
                .eval_arguments(model)
                .into_iter()
                .map(|(low, high)| (u32::from(low), u32::from(high)))
                .collect();

            table
                .entry(output)
                .or_default()
                .entry(input)
                .or_default()
                .push(fn_spec);
        }
    }
    table
}
