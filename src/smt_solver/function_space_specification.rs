use crate::smt_solver::typed_ast::{AstType, TypedAst, TypedAstInterval};
use crate::smt_solver::{
    Monotonicity, model_eval_fn_spec_args, model_eval_fn_spec_output, model_eval_int_function,
    signature_is_boolean,
};
use std::collections::BTreeMap;
use z3::Model;
use z3::ast::Bool;

/// A single input-space and output-value specification for an update function.
/// It consists of the input space bounds (vector of low-high intervals) and the output
/// value bounds (low-high interval).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FnSpec {
    /// Intervals specifying the input space bounds, one for each argument.
    pub args: Vec<TypedAstInterval>,
    /// Interval specifying the output value bounds.
    pub out: TypedAstInterval,
}

impl FnSpec {
    pub fn new(args: &[TypedAstInterval], out: &TypedAstInterval) -> Self {
        Self {
            args: args.to_vec(),
            out: out.clone(),
        }
    }

    /// Build a function specification from the given low-high bounds for the arguments and output.
    pub fn from_bounds(
        args_low: &[TypedAst],
        args_high: &[TypedAst],
        out_low: &TypedAst,
        out_high: &TypedAst,
    ) -> Self {
        assert_eq!(args_low.len(), args_high.len());

        let args = args_low
            .iter()
            .zip(args_high)
            .map(|(low, high)| TypedAstInterval::new(low, high))
            .collect::<Vec<_>>();

        Self {
            args,
            out: TypedAstInterval::new(out_low, out_high),
        }
    }

    /// Build a consistency lemma for two function specifications.
    ///
    /// The lemma has the form: if the input intervals intersect position-wise, then the
    /// output intervals must also intersect.
    pub fn mk_consistency_lemma(&self, other: &FnSpec) -> Bool {
        assert_eq!(self.args.len(), other.args.len());

        let assumptions = self
            .args
            .iter()
            .zip(&other.args)
            .map(|(arg, other_arg)| arg.mk_intersects_bool(other_arg))
            .collect::<Vec<_>>();

        let consequent = self.out.mk_intersects_bool(&other.out);

        if assumptions.is_empty() {
            consequent
        } else {
            Bool::and(&assumptions).implies(&consequent)
        }
    }

    pub fn mk_assertion_hybrid(a: &FnSpec, b: &FnSpec, combinations_cutoff: u64) -> Vec<Bool> {
        // 1. Collect all the "Failure to Intersect" conditions for the fallback
        // AND count how many branches the pure CNF generator would create.
        let mut failure_conditions = Vec::new();
        let mut cnf_combinations = 1u64; // TODO: Detect overflow of this value.

        for index in 0..a.args.len() {
            let a_low = a.args[index].low.as_bool().unwrap();
            let a_high = a.args[index].high.as_bool().unwrap();
            let b_low = b.args[index].low.as_bool().unwrap();
            let b_high = b.args[index].high.as_bool().unwrap();

            // Calculate CNF branches for this dimension
            let mut branches = 1;

            // Failure 1: a_low is True AND b_high is False
            if a_low.as_bool() != Some(false) && b_high.as_bool() != Some(true) {
                branches += 1;
                let mut fail1 = Vec::new();
                if a_low.as_bool() != Some(true) {
                    fail1.push(a_low.clone());
                }
                if b_high.as_bool() != Some(false) {
                    fail1.push(b_high.not());
                }

                if fail1.len() == 1 {
                    failure_conditions.push(fail1[0].clone());
                } else if fail1.len() > 1 {
                    failure_conditions.push(Bool::and(&fail1));
                }
            }

            // Failure 2: b_low is True AND a_high is False
            if b_low.as_bool() != Some(false) && a_high.as_bool() != Some(true) {
                branches += 1;
                let mut fail2 = Vec::new();
                if b_low.as_bool() != Some(true) {
                    fail2.push(b_low.clone());
                }
                if a_high.as_bool() != Some(false) {
                    fail2.push(a_high.not());
                }

                if fail2.len() == 1 {
                    failure_conditions.push(fail2[0].clone());
                } else if fail2.len() > 1 {
                    failure_conditions.push(Bool::and(&fail2));
                }
            }

            cnf_combinations *= branches;
        }

        // THRESHOLD CHECK:
        // If combinations are <= 64, pure CNF is blazing fast. Use your original CNF generator!
        // (You can tune this number between 32 and 256 depending on your solver's sweet spot).
        if cnf_combinations <= combinations_cutoff {
            return Self::mk_assertion_cnf(a, b); // <--- Call your existing Cartesian function here
        }

        // --- FALLBACK STRATEGY ---
        // The query is too big for Cartesian product.
        // We emit the Shallow O(N) De Morgan flat structure.

        let mut assertions = Vec::new();
        let a_out_low = a.out.low.as_bool().unwrap();
        let a_out_high = a.out.high.as_bool().unwrap();
        let b_out_low = b.out.low.as_bool().unwrap();
        let b_out_high = b.out.high.as_bool().unwrap();

        // Clause 1: (Input Fails) OR (a_out_low <= b_out_high)
        if a_out_low.as_bool() != Some(false) && b_out_high.as_bool() != Some(true) {
            let mut c1 = failure_conditions.clone();
            if a_out_low.as_bool() != Some(true) {
                c1.push(a_out_low.not());
            }
            if b_out_high.as_bool() != Some(false) {
                c1.push(b_out_high.clone());
            }
            assertions.push(Bool::or(&c1));
        }

        // Clause 2: (Input Fails) OR (b_out_low <= a_out_high)
        if b_out_low.as_bool() != Some(false) && a_out_high.as_bool() != Some(true) {
            let mut c2 = failure_conditions;
            if b_out_low.as_bool() != Some(true) {
                c2.push(b_out_low.not());
            }
            if a_out_high.as_bool() != Some(false) {
                c2.push(a_out_high.clone());
            }
            assertions.push(Bool::or(&c2));
        }

        assertions
    }

    /// Recursively generates the Cartesian product for the flattened premise.
    fn generate_premise_combinations(
        a: &FnSpec,
        b: &FnSpec,
        index: usize,
        current_clause: Vec<Bool>,
        all_clauses: &mut Vec<Vec<Bool>>,
    ) {
        if index == a.args.len() {
            all_clauses.push(current_clause);
            return;
        }

        // Branch 1: Pick (a.low OR b.low)
        let mut branch1 = current_clause.clone();
        let a_low = a.args[index].low.as_bool().unwrap();
        let b_low = b.args[index].low.as_bool().unwrap();
        if a_low.as_bool() != Some(true) && b_low.as_bool() != Some(true) {
            // Only generate the branch if it is not immediate tautology
            if a_low.as_bool() != Some(false) {
                branch1.push(a_low.clone());
            }
            if b_low.as_bool() != Some(false) {
                branch1.push(b_low.clone());
            }
            Self::generate_premise_combinations(a, b, index + 1, branch1, all_clauses);
        }

        // Branch 2: Pick (!a.high OR !b.high)
        let mut branch2 = current_clause;
        let a_high = a.args[index].high.as_bool().unwrap();
        let b_high = b.args[index].high.as_bool().unwrap();
        if a_high.as_bool() != Some(false) && b_high.as_bool() != Some(false) {
            if a_high.as_bool() != Some(true) {
                branch2.push(a_high.not());
            }
            if b_high.as_bool() != Some(true) {
                branch2.push(b_high.not());
            }
            Self::generate_premise_combinations(a, b, index + 1, branch2, all_clauses);
        }
    }

    /// Directly asserts the mathematically flattened CNF logic.
    pub fn mk_assertion_cnf(a: &FnSpec, b: &FnSpec) -> Vec<Bool> {
        let mut premise_combinations = Vec::new();

        // Generate the 2^N combinations for the inputs
        Self::generate_premise_combinations(a, b, 0, Vec::new(), &mut premise_combinations);

        let mut assertions = Vec::new();
        // For every combination, construct the two final clauses
        for combo in premise_combinations {
            // Clause 1: [Premise Combo] OR (!out_A.low OR out_B.high)
            let mut c1 = combo.clone();
            let a_low = a.out.low.as_bool().unwrap();
            let b_high = b.out.high.as_bool().unwrap();
            if a_low.as_bool() != Some(false) && b_high.as_bool() != Some(true) {
                let mut is_tautology = false;
                if a_low.as_bool() != Some(true) {
                    if c1.contains(a_low) {
                        is_tautology = true;
                    }
                    c1.push(a_low.not());
                }
                if b_high.as_bool() != Some(false) {
                    if c1.contains(&b_high.not()) {
                        is_tautology = true;
                    }
                    c1.push(b_high.clone());
                }

                if !is_tautology {
                    assertions.push(Bool::or(&c1));
                }
            }

            // Clause 2: [Premise Combo] OR (!out_B.low OR out_A.high)
            let mut c2 = combo;
            let b_low = b.out.low.as_bool().unwrap();
            let a_high = a.out.high.as_bool().unwrap();
            if b_low.as_bool() != Some(false) && a_high.as_bool() != Some(true) {
                let mut is_tautology = false;
                if b_low.as_bool() != Some(true) {
                    if c2.contains(b_low) {
                        is_tautology = true;
                    }
                    c2.push(b_low.not());
                }
                if a_high.as_bool() != Some(false) {
                    if c2.contains(&a_high.not()) {
                        is_tautology = true;
                    }
                    c2.push(a_high.clone());
                }

                if !is_tautology {
                    assertions.push(Bool::or(&c2));
                }
            }
        }

        assertions
    }

    /// Check syntactically whether the input spaces can overlap in any model.
    ///
    /// The input spaces can overlap when every corresponding pair of Boolean argument intervals
    /// can contain a common value.
    pub fn can_have_overlap_inputs(&self, other: &FnSpec) -> bool {
        assert_eq!(self.args.len(), other.args.len());

        self.args
            .iter()
            .zip(&other.args)
            .all(|(arg, other_arg)| arg.can_have_overlap(other_arg))
    }

    /// Check syntactically whether the output intervals can be disjoint in some model.
    ///
    pub fn can_have_disjoint_output(&self, other: &FnSpec) -> bool {
        self.out.can_be_disjoint(&other.out)
    }

    /// Returns true if every pair of argument bounds intersect in `model`.
    pub fn argument_bounds_intersect_in_model(&self, other: &FnSpec, model: &Model) -> bool {
        // Use .all() to short-circuit as soon as any pair of argument bounds does not intersect.
        self.args.iter().zip(&other.args).all(|(arg, other_arg)| {
            let arg_bounds = arg
                .eval_in(model)
                .expect("Precondition violation: Argument cannot be evaluated.")
                .as_value_bounds()
                .expect("Precondition violation: Argument bounds cannot be evaluated.");
            let other_arg_bounds = other_arg
                .eval_in(model)
                .expect("Precondition violation: Argument cannot be evaluated.")
                .as_value_bounds()
                .expect("Precondition violation: Argument bounds cannot be evaluated.");
            boolean_value_bounds_intersect_in_model(arg_bounds, other_arg_bounds)
        })
    }

    /// Returns true if the given function application violates this specification in the provided
    /// model, i.e., if the arguments evaluate to values within the input space bounds but the function
    /// output evaluates to a value outside the output bounds.
    pub fn application_violates_in_model(&self, app: &TypedAst, model: &Model) -> bool {
        let (args, output) = model_eval_int_function(app, model);
        let out_bounds = model_eval_fn_spec_output(self, model);
        // If the output is within the output bounds, specification cannot be violated.
        if out_bounds.0 <= output && output <= out_bounds.1 {
            return false;
        }

        let arg_bounds = model_eval_fn_spec_args(self, model);
        args.iter()
            .zip(arg_bounds)
            .all(|(arg, (low, high))| low <= *arg && *arg <= high)
    }

    /// Build a lemma which states that if the given function app's arguments are within the input
    /// space bounds of this specification, then the function output must be within the output bounds.
    pub fn mk_application_in_space_lemma(&self, app: &TypedAst) -> Bool {
        assert!(app.as_dyn_ref().is_app());
        let app_args = app
            .typed_children()
            .expect("Correctness violation: Invalid argument types.");
        assert_eq!(app_args.len(), self.args.len());

        let assumptions = app_args
            .into_iter()
            .zip(&self.args)
            .map(|(arg, interval_arg)| {
                let low_le_arg = interval_arg
                    .low()
                    .le(&arg)
                    .expect("Correctness violation: Invalid function argument types.");
                let arg_le_high = arg
                    .le(interval_arg.high())
                    .expect("Correctness violation: Invalid function argument types.");
                Bool::and(&[low_le_arg, arg_le_high])
            })
            .collect::<Vec<_>>();

        let low_le_app = self
            .out
            .low()
            .le(app)
            .expect("Correctness violation: Invalid function output types.");
        let app_le_high = app
            .le(self.out.high())
            .expect("Correctness violation: Invalid function output types.");
        let consequent = Bool::and(&[low_le_app, app_le_high]);

        if assumptions.is_empty() {
            // If there are no assumptions, the function is nulary and must follow the output bounds.
            consequent
        } else {
            Bool::and(&assumptions).implies(&consequent)
        }
    }

    /// Assert that the function specification has the given input space arity.
    pub fn assert_valid_arity(&self, arity: usize) {
        assert_eq!(self.args.len(), arity);
    }

    /// Get an iterator over the argument bounds (low and high) for each argument.
    pub fn argument_bounds(&self) -> impl Iterator<Item = &TypedAstInterval> {
        self.args.iter()
    }

    /// Get the output bounds (low and high) for the specified output interval.
    pub fn output_bounds(&self) -> &TypedAstInterval {
        &self.out
    }

    /// Get the argument types of this function specification.
    pub fn signature(&self) -> (Vec<AstType>, AstType) {
        (
            self.args.iter().map(|arg| arg.ast_type()).collect(),
            self.output_type(),
        )
    }

    /// Get the output type of this function specification.
    pub fn output_type(&self) -> AstType {
        self.out.ast_type()
    }

    /// Check if this function specification corresponds to a Boolean function.
    pub fn is_boolean(&self) -> bool {
        let signature = self.signature();
        signature_is_boolean(&signature)
    }

    /// Check if this function specification has Boolean arguments.
    pub fn has_boolean_arguments(&self) -> bool {
        let (args, _) = self.signature();
        args.iter().any(|arg| arg == &AstType::Bool)
    }

    /// Check if this function specification has Boolean output.
    pub fn has_boolean_output(&self) -> bool {
        let (_, output) = self.signature();
        output == AstType::Bool
    }

    /// Returns true if this specification has boolean output with constant bounds `[0, 1]`.
    pub fn has_boolean_output_0_1(&self) -> bool {
        self.has_boolean_output()
            && self.output_bounds().low.as_value() == Some(0)
            && self.output_bounds().high.as_value() == Some(1)
    }

    /// Extend this function space specification with the given argument monotonicity to create a
    /// monotone function space specification.
    ///
    /// This is currently only supported for Boolean function specifications.
    pub fn extend_with_monotonicity_boolean(
        self,
        arg_monotonicity: &BTreeMap<usize, Monotonicity>,
    ) -> MonotoneFnSpec {
        MonotoneFnSpec::new_boolean(&self, arg_monotonicity)
    }
}

/// A function space specification extended according to argument monotonicity.
///
/// `original` keeps the declared specification unchanged. `up` and `down` contain
/// argument-space variants where monotone argument bounds are replaced with constants
/// according to their monotonicity.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MonotoneFnSpec {
    pub original: FnSpec,
    pub up: FnSpec,
    pub down: FnSpec,
}

impl MonotoneFnSpec {
    /// Create a new monotone function space specification for a Boolean function.
    ///
    /// TODO: Currently, this only supports Boolean function specifications.
    ///       This can be lifted in the future to handle non-Boolean functions but we
    ///       would need to provide min-max int bounds for the arguments and output.
    pub fn new_boolean(
        original: &FnSpec,
        argument_monotonicity: &BTreeMap<usize, Monotonicity>,
    ) -> Self {
        assert!(original.is_boolean());

        let mut up_args = original.args.clone();
        let mut down_args = original.args.clone();

        for (&arg_index, monotonicity) in argument_monotonicity {
            let up_arg = up_args
                .get_mut(arg_index)
                .expect("Monotone argument index must be within function arity.");
            let down_arg = down_args
                .get_mut(arg_index)
                .expect("Monotone argument index must be within function arity.");
            let zero = up_arg.ast_type().new_value(0);
            let one = up_arg.ast_type().new_value(1);

            match monotonicity {
                Monotonicity::Positive => {
                    *up_arg = up_arg.with_high(&one);
                    *down_arg = down_arg.with_low(&zero);
                }
                Monotonicity::Negative => {
                    *up_arg = up_arg.with_low(&zero);
                    *down_arg = down_arg.with_high(&one);
                }
            }
        }

        let out_zero = original.out.ast_type().new_value(0);
        let out_one = original.out.ast_type().new_value(1);
        let up_out = original.out.with_high(&out_one);
        let down_out = original.out.with_low(&out_zero);

        Self {
            original: original.clone(),
            up: FnSpec::new(&up_args, &up_out),
            down: FnSpec::new(&down_args, &down_out),
        }
    }

    /// All three function space variants: original, up, and down.
    pub fn all_specs(&self) -> [&FnSpec; 3] {
        [&self.original, &self.up, &self.down]
    }

    /// Get the argument and output types of this function specification.
    pub fn signature(&self) -> (Vec<AstType>, AstType) {
        self.original.signature()
    }

    /// Get the output type of this function specification.
    pub fn output_type(&self) -> AstType {
        self.original.output_type()
    }

    /// Return true if both specifications have the same original constant boolean output (i.e.,
    /// `low=high` with the same value). Such pairs do not require consistency lemmas.
    ///
    /// If the original output is the same, the up and down will also be the same (not necessarily constant).
    pub fn have_same_orig_constant_output(&self, other: &MonotoneFnSpec) -> bool {
        matches!(
            (
                self.original.out.as_value_bounds(),
                other.original.out.as_value_bounds(),
            ),
            (Some((self_low, self_high)), Some((other_low, other_high)))
                if self_low == self_high && other_low == other_high && self_low == other_low
        )
    }
}

/// Returns true if two Boolean value bounds intersect in the same way as
/// [`TypedAstInterval::intersects_bool`].
pub(crate) fn boolean_value_bounds_intersect_in_model(
    (low1, high1): (u32, u32),
    (low2, high2): (u32, u32),
) -> bool {
    let self_singleton = low1 == high1;
    let other_singleton = low2 == high2;
    if self_singleton && other_singleton {
        high1 == low2
    } else {
        true
    }
}
