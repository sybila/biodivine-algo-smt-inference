use crate::smt_solver::extensions::monotonicity::{FunctionMonotonicity, Monotonicity};
use crate::smt_solver::utils::{TypedAst, model_eval_int_function};
use linked_hash_set::LinkedHashSet;
use log::debug;
use std::collections::BTreeMap;
use z3::Model;
use z3::ast::Bool;

/// Make a lemma which states that for the two applications of this function,
/// the argument monotonicity properties stored in this [`FunctionMonotonicity`] must hold.
pub fn mk_monotonicity_lemma(
    fn_data: &FunctionMonotonicity,
    app1: &TypedAst,
    app2: &TypedAst,
) -> Option<Bool> {
    assert!(app1.as_dyn_ref().is_app());
    assert!(app2.as_dyn_ref().is_app());
    assert_eq!(
        app1.as_dyn_ref().decl().name(),
        app2.as_dyn_ref().decl().name()
    );
    assert_eq!(app1.as_dyn_ref().decl().name(), fn_data.name);

    let app1_args = app1
        .typed_children()
        .expect("Correctness violation: Invalid argument types.");
    let app2_args = app2
        .typed_children()
        .expect("Correctness violation: Invalid argument types.");

    let assumptions = app1_args
        .into_iter()
        .zip(app2_args)
        .enumerate()
        .filter(|(_, (arg1, arg2))| *arg1 != *arg2)
        .map(|(i, (arg1, arg2))| {
            match fn_data.monotone_arguments.get(&i) {
                Some(Monotonicity::Positive) => arg1.le(&arg2), // arg1 <= arg2
                Some(Monotonicity::Negative) => arg2.le(&arg1), // arg1 >= arg2
                None => arg1.eq(&arg2),                         // arg1 == arg2
            }
            .unwrap_or_else(|_| unreachable!("`arg1` and `arg2` always have the same type"))
        })
        .collect::<Vec<_>>();

    if !assumptions.is_empty() {
        let comparison = app1.le(app2).unwrap_or_else(|_e| {
            unreachable!("`app1` and `app2` always have the same type.");
        });

        Some(Bool::and(&assumptions).implies(&comparison))
    } else {
        None
    }
}

/// Returns true if `left` is a "greater" input vector than `right` with respect to
/// input monotonicity. The method also returns false if the vectors are incomparable.
///
/// The method uses information about argument monotonicity stored
/// in this [`FunctionMonotonicity`].
fn is_greater_input_vector(fn_data: &FunctionMonotonicity, left: &[u32], right: &[u32]) -> bool {
    for i in 0..fn_data.symbol.arity() {
        let left_arg = left[i];
        let right_arg = right[i];
        if left_arg == right_arg {
            // Left can only be lesser based on arguments that have different values.
            continue;
        }

        match fn_data.monotone_arguments.get(&i) {
            None => {
                // If the input vectors differ in a non-monotonic input, they are
                // incomparable, therefore, left is not "greater".
                return false;
            }
            Some(Monotonicity::Positive) => {
                // The left input needs to be higher or equal for the left
                // input vector to be considered "greater".
                if left_arg < right_arg {
                    return false;
                }
            }
            Some(Monotonicity::Negative) => {
                // Reversed: Left needs to be lower or equal for the left
                // input vector to be considered "greater".
                if left_arg > right_arg {
                    return false;
                }
            }
        }
    }

    true
}

/// Check usages of this function in the given `model`. If the usages are not monotonic,
/// lazily generate the monotonicity lemmas necessary to prevent these breaking cases
/// in future models.
pub fn generate_broken_monotonicity_lemmas(
    fn_data: &FunctionMonotonicity,
    model: &Model,
    occurrences: &LinkedHashSet<TypedAst>,
) -> Vec<Bool> {
    let mut created_lemmas = Vec::new();

    // First, build a table which holds the evaluated arguments and their output for each
    // known function application.
    let mut table: BTreeMap<u32, BTreeMap<Vec<u32>, Vec<TypedAst>>> = BTreeMap::new();

    for app in occurrences.iter() {
        let (args, output) = model_eval_int_function(app, model);
        let output_grouped_rows = table.entry(output).or_default();
        let row_applications = output_grouped_rows.entry(args).or_default();
        row_applications.push(app.clone());
    }

    // Second, for all inputs that generate value `H`, check all inputs that generate value
    // `L` s.t. `L < H`. Some of these input pairs could be breaking monotonicity, assuming
    // we can show that `L` is a "greater" input vector than `H`.

    for (high_output, high_occurrences) in table.iter() {
        for (low_output, low_occurrences) in table.iter() {
            if low_output >= high_output {
                // Only compare occurrences that produce `high_output` with all occurrences
                // that produce a smaller `low_output` value.
                continue;
            }

            for (high_row, high_applications) in high_occurrences.iter() {
                for (low_row, low_applications) in low_occurrences.iter() {
                    // If the low input vector is greater than the high input vector,
                    // we have monotonicity violation, because input(low) >= input(high),
                    // but output(low) < output(high). We need to assert that all
                    // occurrences that resulted in these contradictory observations
                    // are handled properly.
                    if is_greater_input_vector(fn_data, low_row, high_row) {
                        for low_app in low_applications {
                            for high_app in high_applications {
                                debug!(
                                    "Asserting: Monotonicity lemma for {} and {}.",
                                    high_app, low_app
                                );
                                let lemma = mk_monotonicity_lemma(fn_data, high_app, low_app)
                                    .expect("Unreachable: The lemma must exist if it is violated.");
                                created_lemmas.push(lemma);
                            }
                        }
                    }
                }
            }
        }
    }

    created_lemmas
}
