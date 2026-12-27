use crate::smt_solver::utils::{MapDynAst, Monotonicity, fold_not, model_eval_bool};
use std::collections::BTreeMap;
use z3::ast::{Ast, Bool, forall_const};
use z3::{FuncDecl, Model};

/// The name prefix of the fresh atoms over which [`FnSpec::mk_quantified_with`] quantifies the
/// arguments of a specified function.
const SPEC_INPUT_PREFIX: &str = "__spec_input";

/// The default cutoff of [`FnSpec::mk_consistency_assertions`]: the largest number of clauses for
/// which a consistency lemma is expanded to CNF.
pub const DEFAULT_CNF_EXPANSION_CUTOFF: u64 = 32;

/// A subspace specification of a Boolean function `f`: on every input in a box (one
/// `[low, high]` interval per argument), the output of `f` is in the output interval.
///
/// All bounds are symbolic `Bool` terms (e.g., the atoms of a space), so the box and the output
/// interval may depend on the model. An interval with `low > high` is empty. If an argument
/// interval is empty, the box contains no input and the specification holds for every function
/// (its variants can still constrain the function, see [`MonotoneFnSpec`]). If the output
/// interval is empty and the box is not, no function satisfies the specification.
///
/// **Boolean only:** the function, its arguments, and all bounds are `Bool`, so an interval is
/// `0` (`[0, 0]`), `1` (`[1, 1]`), `*` (`[0, 1]`), or empty in a given model (a non-empty box is
/// then a cube of the input space). Functions with `Int` arguments or output are not supported (see
/// `FunctionData::add_specification`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FnSpec {
    /// The `(low, high)` bounds of each argument.
    args: Vec<(Bool, Bool)>,
    /// The `(low, high)` bounds of the output.
    out: (Bool, Bool),
}

impl FnSpec {
    pub fn new(args: Vec<(Bool, Bool)>, out: (Bool, Bool)) -> Self {
        FnSpec { args, out }
    }

    /// The number of arguments of the specified function.
    pub fn arity(&self) -> usize {
        self.args.len()
    }

    /// The `(low, high)` bounds of each argument.
    pub fn arguments(&self) -> &[(Bool, Bool)] {
        &self.args
    }

    /// The `(low, high)` bounds of the output.
    pub fn output(&self) -> &(Bool, Bool) {
        &self.out
    }

    /// The `up` variant of this specification (see [`MonotoneFnSpec`]).
    fn up(&self, monotone_arguments: &BTreeMap<usize, Monotonicity>) -> FnSpec {
        self.closure(monotone_arguments, true)
    }

    /// The `down` variant of this specification (see [`MonotoneFnSpec`]).
    fn down(&self, monotone_arguments: &BTreeMap<usize, Monotonicity>) -> FnSpec {
        self.closure(monotone_arguments, false)
    }

    /// The `up` (`upward`) or `down` variant of this specification.
    ///
    /// Essentially, it relaxes some of the bounds of the arguments to account for monotonicity.
    fn closure(&self, monotone_arguments: &BTreeMap<usize, Monotonicity>, upward: bool) -> FnSpec {
        let mut args = self.args.clone();
        for (&arg_index, &monotonicity) in monotone_arguments {
            let (low, high) = &mut args[arg_index];
            // The output grows with a positive argument and falls with a negative one.
            // Boolean only: the new bound is `1` or `0`, the end of the argument's domain.
            if (monotonicity == Monotonicity::Positive) == upward {
                *high = Bool::from_bool(true);
            } else {
                *low = Bool::from_bool(false);
            }
        }
        let out = if upward {
            (self.out.0.clone(), Bool::from_bool(true))
        } else {
            (Bool::from_bool(false), self.out.1.clone())
        };
        FnSpec { args, out }
    }

    /// Whether the output interval is the constant `[0, 1]`, so that the specification trivially
    /// holds for every Boolean function. This is a syntactic check: symbolic bounds are never
    /// trivial.
    pub fn has_trivial_output_interval(&self) -> bool {
        self.out.0.as_bool() == Some(false) && self.out.1.as_bool() == Some(true)
    }

    /// The specification lemma for one function `application`: if its arguments are in the box,
    /// its output is in the output interval. For a function without arguments, this is only the
    /// output condition.
    ///
    /// # Panics
    ///
    /// `application` must be an application of a Boolean function with [`Self::arity`]
    /// arguments.
    pub fn mk_application_lemma(&self, application: &Bool) -> Bool {
        assert!(
            application.is_app(),
            "Precondition violation: Not a function application."
        );
        let arguments = application
            .children()
            .iter()
            .map(|argument| {
                argument
                    .as_bool()
                    .expect("Precondition violation: Function argument is not a `Bool`.")
            })
            .collect::<Vec<_>>();
        self.mk_condition(&arguments, application)
    }

    /// The specification at one input: if `arguments` lie in the input box, `output` lies in the
    /// output interval. For a function without arguments, this is only the output condition.
    ///
    /// This is internally used by [`Self::mk_application_lemma`], but `output` can be more
    /// general: it can be an application but also an arbitrary expression (e.g., the output of a
    /// fully specified update function applied to `arguments`).
    ///
    /// # Panics
    ///
    /// There must be [`Self::arity`] arguments.
    pub fn mk_condition(&self, arguments: &[Bool], output: &Bool) -> Bool {
        assert_eq!(
            arguments.len(),
            self.arity(),
            "Precondition violation: Wrong number of arguments."
        );

        // "If the arguments lie in the input box, then the output is in the output interval".
        let in_box = arguments
            .iter()
            .zip(&self.args)
            .map(|(argument, bounds)| mk_in_interval(argument, bounds))
            .collect::<Vec<_>>();
        let in_output = mk_in_interval(output, &self.out);

        // If there are no arguments, the function is constant and the output must be in the
        // output interval regardless.
        if in_box.is_empty() {
            in_output
        } else {
            Bool::and(&in_box).implies(&in_output)
        }
    }

    /// The consistency lemma for two specifications of one function: if their boxes intersect,
    /// then `self.out.low <= other.out.high`.
    ///
    /// When working with [`MonotoneFnSpec`], this lemma is needed for the `up` variant of one
    /// specification and the `down` variant of another.
    ///
    /// This is the lemma created as one formula. The instantiated trap-space extensions assert
    /// it as [`Self::mk_consistency_assertions`] (either multiple CNF clauses or one disjunction).
    ///
    /// # Panics
    ///
    /// Both specifications must have the same arity.
    pub fn mk_consistency_lemma(&self, other: &FnSpec) -> Bool {
        assert_eq!(
            self.arity(),
            other.arity(),
            "Precondition violation: Specifications of different arity."
        );

        // Boolean only: two intervals intersect if both contain `0` or both contain `1`.
        let boxes_intersect = self
            .args
            .iter()
            .zip(&other.args)
            .map(|((low, high), (other_low, other_high))| {
                Bool::or(&[
                    Bool::and(&[low.not(), other_low.not()]),
                    Bool::and(&[high, other_high]),
                ])
            })
            .collect::<Vec<_>>();
        let outputs_consistent = self.out.0.implies(&other.out.1);

        // If there are no arguments, the function is constant and the output must be consistent
        // regardless.
        if boxes_intersect.is_empty() {
            outputs_consistent
        } else {
            Bool::and(&boxes_intersect).implies(&outputs_consistent)
        }
    }

    /// Create the consistency lemma ([`Self::mk_consistency_lemma`]) as a list of assertions whose
    /// conjunction is equivalent to it, with constant bounds simplified away. Empty if the lemma
    /// trivially holds.
    ///
    /// - If the lemma's CNF has at most `cnf_expansion_cutoff` clauses (up to `2^arity`), these
    ///   clauses are returned as multiple assertions.
    /// - Otherwise, one disjunction of size linear in the arity is returned. It is only equivalent
    ///   if every argument interval is non-empty (`low <= high`). A cutoff of `0` always gives
    ///   this.
    ///
    /// **Boolean only:** both forms rely on two-valued intervals.
    ///
    /// # Panics
    ///
    /// Both specifications must have the same arity.
    pub fn mk_consistency_assertions(
        &self,
        other: &FnSpec,
        cnf_expansion_cutoff: u64,
    ) -> Vec<Bool> {
        assert_eq!(
            self.arity(),
            other.arity(),
            "Precondition violation: Specifications of different arity."
        );

        // The lemma says "either the intervals of some argument do not intersect, or
        // `self.out.low <= other.out.high`" (for an `up` and a `down` variant: the output
        // intervals intersect). Formally `!I_1 | ... | !I_n | C`, where `I_i` says that the
        // intervals of argument `i` intersect, and `C` is `!self.out.low | other.out.high`.
        // - CNF: `!I_i` is `(low_i | other_low_i) & (!high_i | !other_high_i)`; each clause takes
        //   one of these two parts (*branches*) per argument.
        // - Single disjunction (non-empty intervals only): `!I_i` is
        //   `(low_i & !other_high_i) | (other_low_i & !high_i)`.

        // The output part `C`.
        let Some(output) = mk_clause([fold_not(&self.out.0), other.out.1.clone()]) else {
            return Vec::new();
        };

        // Per argument, the branches of `!I_i` that are not constant `true`.
        let mut branches = Vec::new();
        let mut clause_count = 1u64;
        for ((low, high), (other_low, other_high)) in self.args.iter().zip(&other.args) {
            let argument_branches = [
                mk_clause([low.clone(), other_low.clone()]),
                mk_clause([fold_not(high), fold_not(other_high)]),
            ]
            .into_iter()
            .flatten()
            .collect::<Vec<_>>();
            if argument_branches.is_empty() {
                // `!I_i` is `true`: the intervals never intersect, so the lemma holds.
                return Vec::new();
            }
            if argument_branches.iter().any(Vec::is_empty) {
                // `!I_i` is `false`: the intervals always intersect, so the argument adds
                // nothing to the clauses.
                continue;
            }
            clause_count = clause_count.saturating_mul(argument_branches.len() as u64);
            branches.push(argument_branches);
        }

        if clause_count <= cnf_expansion_cutoff {
            // One clause per combination of branches.
            let mut clauses = vec![output];
            for argument_branches in &branches {
                clauses = clauses
                    .iter()
                    .flat_map(|clause| {
                        argument_branches.iter().map(move |branch| {
                            let mut clause = clause.clone();
                            clause.extend(branch.iter().cloned());
                            clause
                        })
                    })
                    .collect();
            }
            clauses
                .into_iter()
                .filter(|clause| !is_tautology(clause))
                .map(|clause| Bool::or(&clause))
                .collect()
        } else {
            // A single disjunction with the per-argument "disjoint" conditions.
            let mut disjuncts = output;
            for ((low, high), (other_low, other_high)) in self.args.iter().zip(&other.args) {
                for (lower, upper) in [(low, other_high), (other_low, high)] {
                    match mk_conjunction([lower.clone(), fold_not(upper)]) {
                        Conjunction::False => {}
                        Conjunction::True => return Vec::new(),
                        Conjunction::Formula(formula) => disjuncts.push(formula),
                    }
                }
            }
            vec![Bool::or(&disjuncts)]
        }
    }

    /// The whole specification as one formula about `function`:
    /// `forall x: x in in_box -> function(x) in out_interval` (see [`Self::mk_quantified_with`]).
    ///
    /// # Panics
    ///
    /// `function` must be a Boolean function with [`Self::arity`] arguments.
    pub fn mk_quantified(&self, function: &FuncDecl) -> Bool {
        self.mk_quantified_with(|arguments| {
            function
                .apply(&arguments.iter().dyn_vec())
                .as_bool()
                .expect("Precondition violation: Function output is not a `Bool`.")
        })
    }

    /// The whole specification as one formula, with the output given as an expression of the
    /// arguments: `forall x: x in in_box -> output(x) in out_interval`, where `x` are fresh
    /// atoms bound by the quantifier. For example, `output` can apply an uninterpreted function
    /// ([`Self::mk_quantified`]) or inline the expression of a known one. For a function without
    /// arguments, there is no quantifier, only the output condition.
    pub fn mk_quantified_with(&self, output: impl FnOnce(&[Bool]) -> Bool) -> Bool {
        // Fresh constants cannot clash with the symbols in the bounds.
        let arguments = (0..self.arity())
            .map(|_| Bool::fresh_const(SPEC_INPUT_PREFIX))
            .collect::<Vec<_>>();
        let output = output(&arguments);
        let condition = self.mk_condition(&arguments, &output);

        // If there are no arguments, the function is constant and the output must be in the
        // output interval regardless. Otherwise, quantify over the fresh arguments.
        if arguments.is_empty() {
            condition
        } else {
            forall_const(&arguments.iter().dyn_vec(), &[], &condition)
        }
    }

    /// The whole specification as a quantifier-free formula, with the output given as an
    /// expression of the arguments: the finite conjunction over every Boolean input `x` of
    /// `x in in_box -> output(x) in out_interval`.
    ///
    /// For Boolean arguments and output, this is equivalent to [`Self::mk_quantified_with`], but
    /// it avoids a quantifier over fresh inputs, whose free symbolic bounds Z3 cannot always
    /// reason about (it may return `UNKNOWN` with `(incomplete quantifiers)`). The formula has
    /// `2^arity` conjuncts (one when there are no arguments), so callers should keep the arity
    /// small.
    pub fn mk_expanded_with(&self, output: impl Fn(&[Bool]) -> Bool) -> Bool {
        let arity = self.arity();
        let count = 1usize
            .checked_shl(u32::try_from(arity).expect("Function arity fits in u32."))
            .expect("Function arity is too large for a finite Boolean expansion.");
        let mut conjuncts = Vec::with_capacity(count);
        for bits in 0..count {
            let arguments = (0..arity)
                .map(|index| Bool::from_bool((bits >> index) & 1 == 1))
                .collect::<Vec<_>>();
            let output = output(&arguments);
            conjuncts.push(self.mk_condition(&arguments, &output));
        }
        Bool::and(&conjuncts)
    }

    /// The whole specification as a quantifier-free formula that exploits the monotonicity
    /// of `monotone_arguments`: instead of every Boolean input, it evaluates `output` at the
    /// extreme points of the box, enumerating only non-monotonic arguments.
    ///
    /// If `f` is positive (negative) monotone in an argument, its minimum over a box is at
    /// the lower (upper) bound and its maximum at the upper (lower) bound. Hence, for a
    /// non-empty box, `f` stays inside the output interval on the whole box iff its minimum
    /// is at least the lower output bound and its maximum is at most the upper output bound.
    /// An argument without a known monotonicity is enumerated at its lower and upper bound
    /// (only one value if they are syntactically equal). The formula is guarded so an empty
    /// box still satisfies the specification vacuously.
    ///
    /// The result is equivalent to [`Self::mk_expanded_with`] (and [`Self::mk_quantified_with`])
    /// for every function monotone in `monotone_arguments`. With no monotone arguments, it
    /// evaluates at the box boundaries instead of all constant inputs; for the common concrete
    /// boxes these coincide. The number of evaluations is `2^(number of non-monotonic
    /// arguments)` times the number of non-trivial output-bound checks (at most two).
    ///
    /// # Panics
    ///
    /// Every index in `monotone_arguments` must be a valid argument index.
    pub fn mk_expanded_monotone_with(
        &self,
        output: impl Fn(&[Bool]) -> Bool,
        monotone_arguments: &BTreeMap<usize, Monotonicity>,
    ) -> Bool {
        let arity = self.arity();
        assert!(
            monotone_arguments.keys().all(|index| *index < arity),
            "Precondition violation: Monotone argument index out of range."
        );

        // A function without arguments is just the output condition.
        if arity == 0 {
            return self.mk_condition(&[], &output(&[]));
        }

        // Enumerate the boundary values of every non-monotonic argument.
        let non_monotone_choices = self
            .args
            .iter()
            .enumerate()
            .filter(|(index, _)| !monotone_arguments.contains_key(index))
            .map(|(_, (low, high))| {
                if low == high {
                    vec![low.clone()]
                } else {
                    vec![low.clone(), high.clone()]
                }
            })
            .collect::<Vec<_>>();
        let mut non_monotone_assignments: Vec<Vec<Bool>> = vec![Vec::new()];
        for choices in &non_monotone_choices {
            let mut next = Vec::with_capacity(non_monotone_assignments.len() * choices.len());
            for assignment in &non_monotone_assignments {
                for choice in choices {
                    let mut extended = assignment.clone();
                    extended.push(choice.clone());
                    next.push(extended);
                }
            }
            non_monotone_assignments = next;
        }

        // For each assignment of the non-monotonic arguments, check the two extreme points of
        // the monotonic arguments: the minimum (`low` of positive, `high` of negative) and the
        // maximum (`high` of positive, `low` of negative).
        let mut conjuncts = Vec::new();
        for non_monotone_assignment in &non_monotone_assignments {
            let mut assignment = non_monotone_assignment.iter();
            let mut minimum = Vec::with_capacity(arity);
            let mut maximum = Vec::with_capacity(arity);
            for (index, (low, high)) in self.args.iter().enumerate() {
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
                        let value = assignment
                            .next()
                            .expect("Correctness violation: Missing non-monotone assignment.");
                        minimum.push(value.clone());
                        maximum.push(value.clone());
                    }
                }
            }

            // `out.low <= output(minimum)`: the lower output bound implies the minimum value.
            let lower = self.out.0.implies(output(&minimum));
            if lower.as_bool() != Some(true) {
                conjuncts.push(lower);
            }
            // `output(maximum) <= out.high`: the maximum value implies the upper output bound.
            let upper = output(&maximum).implies(&self.out.1);
            if upper.as_bool() != Some(true) {
                conjuncts.push(upper);
            }
        }

        // The extreme points lie in the box only when the box is non-empty. An empty box
        // satisfies the specification vacuously, so guard the extreme conditions.
        let non_empty = Bool::and(
            &self
                .args
                .iter()
                .map(|(low, high)| low.implies(high))
                .collect::<Vec<_>>(),
        );
        if non_empty.as_bool() == Some(true) {
            Bool::and(&conjuncts)
        } else {
            non_empty.implies(Bool::and(&conjuncts))
        }
    }

    /// The `(low, high)` values of the argument bounds in `model` (with model completion).
    pub fn eval_arguments(&self, model: &Model) -> Vec<(bool, bool)> {
        self.args
            .iter()
            .map(|(low, high)| (model_eval_bool(low, model), model_eval_bool(high, model)))
            .collect()
    }

    /// The `(low, high)` values of the output bounds in `model` (with model completion).
    pub fn eval_output(&self, model: &Model) -> (bool, bool) {
        (
            model_eval_bool(&self.out.0, model),
            model_eval_bool(&self.out.1, model),
        )
    }
}

/// A subspace specification for a function, with two precomputed variants that
/// account for the monotonicity of its arguments. This is a helper struct that is
/// precomputed once and then used many times to build lemmas.
///
/// - `up`: the lower bound on the output, over the upward closure of the box. A positive
///   argument gets the upper bound `1`, a negative one the lower bound `0`, the other arguments
///   are unchanged, and the output is `[out.low, 1]`.
/// - `down`: the upper bound on the output, over the downward closure of the box (the mirror: a
///   positive argument gets the lower bound `0`, a negative one the upper bound `1`, and the
///   output is `[0, out.high]`).
///
/// The two variants together always imply the original specification. The original implies
/// both for every function that is monotone in the given arguments, **if its box is not
/// empty**. Without monotone arguments, the variants only split the output bounds.
///
/// **Boolean only:** the constants `0` and `1` in the variants are the ends of a Boolean domain.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MonotoneFnSpec {
    original: FnSpec,
    up: FnSpec,
    down: FnSpec,
}

impl MonotoneFnSpec {
    /// # Panics
    ///
    /// The indices in `monotone_arguments` must be valid arguments of `original`.
    pub fn new(original: FnSpec, monotone_arguments: &BTreeMap<usize, Monotonicity>) -> Self {
        MonotoneFnSpec {
            up: original.up(monotone_arguments),
            down: original.down(monotone_arguments),
            original,
        }
    }

    pub fn original(&self) -> &FnSpec {
        &self.original
    }

    pub fn up(&self) -> &FnSpec {
        &self.up
    }

    pub fn down(&self) -> &FnSpec {
        &self.down
    }
}

/// The literals of a clause without the constant `false` ones, or `None` if one of them is the
/// constant `true` (the clause is then a tautology).
fn mk_clause(literals: impl IntoIterator<Item = Bool>) -> Option<Vec<Bool>> {
    let mut clause = Vec::new();
    for literal in literals {
        match literal.as_bool() {
            Some(true) => return None,
            Some(false) => {}
            None => clause.push(literal),
        }
    }
    Some(clause)
}

/// A conjunction of literals with the constant ones folded.
enum Conjunction {
    True,
    False,
    Formula(Bool),
}

/// The conjunction of `literals`, without the constant `true` ones.
fn mk_conjunction(literals: impl IntoIterator<Item = Bool>) -> Conjunction {
    let mut conjunction = Vec::new();
    for literal in literals {
        match literal.as_bool() {
            Some(false) => return Conjunction::False,
            Some(true) => {}
            None => conjunction.push(literal),
        }
    }
    match conjunction.len() {
        0 => Conjunction::True,
        1 => Conjunction::Formula(conjunction.pop().expect("One literal.")),
        _ => Conjunction::Formula(Bool::and(&conjunction)),
    }
}

/// Whether a clause contains a literal and its negation.
fn is_tautology(clause: &[Bool]) -> bool {
    clause.iter().any(|literal| clause.contains(&literal.not()))
}

/// The formula `low <= value <= high`.
fn mk_in_interval(value: &Bool, (low, high): &(Bool, Bool)) -> Bool {
    Bool::and(&[low.implies(value), value.implies(high)])
}

#[cfg(test)]
mod tests {
    use super::{FnSpec, MonotoneFnSpec};
    use crate::smt_solver::utils::Monotonicity;
    use std::collections::BTreeMap;
    use z3::ast::{Ast, Bool};
    use z3::{FuncDecl, SatResult, Solver, Sort};

    fn tt() -> Bool {
        Bool::from_bool(true)
    }

    fn ff() -> Bool {
        Bool::from_bool(false)
    }

    /// A Boolean function `f` with `arity` arguments.
    fn mk_f(arity: usize) -> FuncDecl {
        let bool_sort = Sort::bool();
        FuncDecl::new("f", &vec![&bool_sort; arity], &bool_sort)
    }

    /// The application of `function` to constant arguments.
    fn apply(function: &FuncDecl, args: &[bool]) -> Bool {
        let args = Vec::from_iter(args.iter().map(|it| Bool::from_bool(*it)));
        let args = Vec::from_iter(args.iter().map(|it| it as &dyn Ast));
        function.apply(&args).as_bool().unwrap()
    }

    fn is_sat(assertions: &[Bool]) -> bool {
        let solver = Solver::new();
        for assertion in assertions {
            solver.assert(assertion);
        }
        let result = solver.check();
        assert_ne!(result, SatResult::Unknown);
        result == SatResult::Sat
    }

    #[test]
    fn variants_replace_the_bounds_of_monotone_arguments() {
        let bound = |name: &str| Bool::new_const(name);
        let spec = FnSpec::new(
            vec![
                (bound("l0"), bound("h0")),
                (bound("l1"), bound("h1")),
                (bound("l2"), bound("h2")),
            ],
            (bound("ol"), bound("oh")),
        );
        // Positive in the first argument, negative in the second, the third is not monotone.
        let monotone = BTreeMap::from([(0, Monotonicity::Positive), (1, Monotonicity::Negative)]);
        let spec = MonotoneFnSpec::new(spec, &monotone);

        let up = FnSpec::new(
            vec![
                (bound("l0"), tt()),
                (ff(), bound("h1")),
                (bound("l2"), bound("h2")),
            ],
            (bound("ol"), tt()),
        );
        let down = FnSpec::new(
            vec![
                (ff(), bound("h0")),
                (bound("l1"), tt()),
                (bound("l2"), bound("h2")),
            ],
            (ff(), bound("oh")),
        );
        assert_eq!(*spec.up(), up);
        assert_eq!(*spec.down(), down);
    }

    #[test]
    fn application_lemma_constrains_only_applications_in_the_box() {
        let f = mk_f(2);
        // The box `1*` with the output `1`.
        let spec = FnSpec::new(vec![(tt(), tt()), (ff(), tt())], (tt(), tt()));

        // `f(1, 0)` is in the box, so it cannot be `0`.
        let inside = apply(&f, &[true, false]);
        assert!(!is_sat(&[spec.mk_application_lemma(&inside), inside.not()]));
        // `f(0, 0)` is outside the box, so it can be `0`.
        let outside = apply(&f, &[false, false]);
        assert!(is_sat(&[
            spec.mk_application_lemma(&outside),
            outside.not()
        ]));

        // The quantified formula says the same about every application.
        let formula = spec.mk_quantified(&f);
        assert!(!is_sat(&[formula.clone(), inside.not()]));
        assert!(is_sat(&[formula, outside.not()]));

        // An empty box (the first argument has `low > high`) constrains nothing.
        let empty = FnSpec::new(vec![(tt(), ff()), (ff(), tt())], (tt(), tt()));
        assert!(is_sat(&[empty.mk_application_lemma(&inside), inside.not()]));
    }

    #[test]
    fn consistency_lemma_constrains_only_intersecting_boxes() {
        // `f >= 1` on the box `1*`.
        let lower = FnSpec::new(vec![(tt(), tt()), (ff(), tt())], (tt(), tt()));

        // `f <= 0` on the box `*0`, which intersects `1*` (in `10`).
        let upper = FnSpec::new(vec![(ff(), tt()), (ff(), ff())], (ff(), ff()));
        assert!(!is_sat(&[lower.mk_consistency_lemma(&upper)]));
        // `f <= 0` on the box `0*`, which is disjoint from `1*`.
        let upper = FnSpec::new(vec![(ff(), ff()), (ff(), tt())], (ff(), ff()));
        assert!(is_sat(&[lower.mk_consistency_lemma(&upper)]));
    }

    #[test]
    fn consistency_assertions_are_equivalent_to_the_lemma() {
        let bound = |name: &str| Bool::new_const(name);
        let [x0, y0, x1, y1, u0, v0, p, q] =
            ["x0", "y0", "x1", "y1", "u0", "v0", "p", "q"].map(bound);
        // Argument 0 is symbolic in both (two CNF branches), argument 1 only in the first (`1` in
        // the second, so one branch), argument 2 is `*` in both (always intersects, no branch).
        let first = FnSpec::new(
            vec![
                (x0.clone(), y0.clone()),
                (x1.clone(), y1.clone()),
                (ff(), tt()),
            ],
            (p, tt()),
        );
        let second = FnSpec::new(
            vec![(u0.clone(), v0.clone()), (tt(), tt()), (ff(), tt())],
            (ff(), q),
        );
        let lemma = first.mk_consistency_lemma(&second);
        // The single-disjunction form needs non-empty argument intervals.
        let non_empty = [x0.implies(&y0), x1.implies(&y1), u0.implies(&v0)];

        for (cutoff, count) in [(32, 2), (0, 1)] {
            let assertions = first.mk_consistency_assertions(&second, cutoff);
            assert_eq!(assertions.len(), count, "cutoff {cutoff}");
            let differs = lemma.iff(Bool::and(&assertions)).not();
            let mut query = non_empty.to_vec();
            query.push(differs);
            assert!(!is_sat(&query), "cutoff {cutoff}");
        }

        // Constant intervals `0` and `1` never intersect: the lemma holds and needs no assertions.
        let zero = FnSpec::new(vec![(ff(), ff())], (tt(), tt()));
        let one = FnSpec::new(vec![(tt(), tt())], (ff(), ff()));
        for cutoff in [32, 0] {
            assert!(zero.mk_consistency_assertions(&one, cutoff).is_empty());
        }
    }

    #[test]
    fn expanded_spec_is_equivalent_to_the_quantified_spec() {
        let f = mk_f(3);
        let with_function = |arguments: &[Bool]| {
            let arguments = arguments
                .iter()
                .map(|it| it as &dyn Ast)
                .collect::<Vec<_>>();
            f.apply(&arguments).as_bool().unwrap()
        };

        // Every combination of concrete interval bounds (including empty intervals), for both
        // the arguments and the output.
        let intervals = [(false, false), (true, true), (false, true), (true, false)];
        for first in intervals {
            for second in intervals {
                for third in intervals {
                    for output in intervals {
                        let spec = FnSpec::new(
                            vec![
                                (Bool::from_bool(first.0), Bool::from_bool(first.1)),
                                (Bool::from_bool(second.0), Bool::from_bool(second.1)),
                                (Bool::from_bool(third.0), Bool::from_bool(third.1)),
                            ],
                            (Bool::from_bool(output.0), Bool::from_bool(output.1)),
                        );
                        let expanded = spec.mk_expanded_with(with_function);
                        let quantified = spec.mk_quantified(&f);
                        assert!(
                            !is_sat(&[expanded.iff(&quantified).not()]),
                            "bounds {first:?} {second:?} {third:?}, output {output:?}"
                        );
                    }
                }
            }
        }

        // Symbolic bounds, as in a candidate trap space whose values the solver chooses.
        let bound = |name: &str| Bool::new_const(name);
        let [l0, h0, l1, h1, l2, h2, ol, oh] =
            ["l0", "h0", "l1", "h1", "l2", "h2", "ol", "oh"].map(bound);
        let non_empty = [
            l0.implies(&h0),
            l1.implies(&h1),
            l2.implies(&h2),
            ol.implies(&oh),
        ];
        let spec = FnSpec::new(
            vec![
                (l0.clone(), h0.clone()),
                (l1.clone(), h1.clone()),
                (l2.clone(), h2.clone()),
            ],
            (ol.clone(), oh.clone()),
        );
        let expanded = spec.mk_expanded_with(with_function);
        let quantified = spec.mk_quantified(&f);
        let mut query = non_empty.to_vec();
        query.push(expanded.iff(&quantified).not());
        assert!(!is_sat(&query));
    }

    #[test]
    fn monotone_expanded_spec_is_equivalent_to_the_quantified_spec() {
        // `output` is monotone (positive) in `x0`, (negative) in `x1`, and non-monotonic in `x2`.
        let monotone =
            BTreeMap::from_iter([(0, Monotonicity::Positive), (1, Monotonicity::Negative)]);
        let output = |arguments: &[Bool]| {
            let [x0, x1, x2] = arguments else {
                panic!("expected 3 arguments");
            };
            Bool::and(&[x0.clone(), x1.not(), x2.clone()])
        };

        // Every combination of concrete interval bounds (including empty intervals), for both
        // the arguments and the output.
        let intervals = [(false, false), (true, true), (false, true), (true, false)];
        for first in intervals {
            for second in intervals {
                for third in intervals {
                    for out in intervals {
                        let spec = FnSpec::new(
                            vec![
                                (Bool::from_bool(first.0), Bool::from_bool(first.1)),
                                (Bool::from_bool(second.0), Bool::from_bool(second.1)),
                                (Bool::from_bool(third.0), Bool::from_bool(third.1)),
                            ],
                            (Bool::from_bool(out.0), Bool::from_bool(out.1)),
                        );
                        let expanded = spec.mk_expanded_monotone_with(output, &monotone);
                        let quantified = spec.mk_quantified_with(output);
                        assert!(
                            !is_sat(&[expanded.iff(&quantified).not()]),
                            "bounds {first:?} {second:?} {third:?}, output {out:?}"
                        );
                    }
                }
            }
        }

        // Symbolic bounds, as in a candidate trap space whose values the solver chooses.
        let bound = |name: &str| Bool::new_const(name);
        let [l0, h0, l1, h1, l2, h2, ol, oh] =
            ["l0", "h0", "l1", "h1", "l2", "h2", "ol", "oh"].map(bound);
        let spec = FnSpec::new(
            vec![
                (l0.clone(), h0.clone()),
                (l1.clone(), h1.clone()),
                (l2.clone(), h2.clone()),
            ],
            (ol.clone(), oh.clone()),
        );
        let expanded = spec.mk_expanded_monotone_with(output, &monotone);
        let quantified = spec.mk_quantified_with(output);
        assert!(
            !is_sat(&[expanded.iff(&quantified).not()]),
            "symbolic bounds must be equivalent (including empty boxes)"
        );
    }

    #[test]
    fn monotone_expansion_enumerates_non_monotone_arguments() {
        // `x0` is positive, `x1` negative, and `x2 ^ x3` is genuinely non-monotonic in `x2`, `x3`.
        let monotone =
            BTreeMap::from_iter([(0, Monotonicity::Positive), (1, Monotonicity::Negative)]);
        let output = |arguments: &[Bool]| {
            let [x0, x1, x2, x3] = arguments else {
                panic!("expected 4 arguments");
            };
            Bool::and(&[x0.clone(), x1.not(), x2.iff(x3).not()])
        };
        let bound = |name: &str| Bool::new_const(name);
        let [l0, h0, l1, h1, l2, h2, l3, h3, ol, oh] =
            ["l0", "h0", "l1", "h1", "l2", "h2", "l3", "h3", "ol", "oh"].map(bound);
        let spec = FnSpec::new(vec![(l0, h0), (l1, h1), (l2, h2), (l3, h3)], (ol, oh));
        let expanded = spec.mk_expanded_monotone_with(output, &monotone);
        let quantified = spec.mk_quantified_with(output);
        assert!(!is_sat(&[expanded.iff(&quantified).not()]));
    }

    #[test]
    fn function_without_arguments() {
        let f = mk_f(0);
        let application = apply(&f, &[]);
        let one = FnSpec::new(vec![], (tt(), tt()));
        let zero = FnSpec::new(vec![], (ff(), ff()));

        // Both lemmas are only the output condition `f = 1`.
        assert!(!is_sat(&[
            one.mk_application_lemma(&application),
            application.not()
        ]));
        assert!(!is_sat(&[one.mk_quantified(&f), application.not()]));

        // `f >= 1` contradicts `f <= 0`, but `f >= 0` does not contradict `f <= 1`.
        assert!(!is_sat(&[one.mk_consistency_lemma(&zero)]));
        assert!(is_sat(&[zero.mk_consistency_lemma(&one)]));
    }
}
