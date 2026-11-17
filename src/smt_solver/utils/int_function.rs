use self::CmpOp::{EQ, GE, LE};
use super::Monotonicity::{self, Negative, Positive};
use super::typed_ast::{AstType, TypedAst};
use biodivine_lib_bdd::{Bdd, BddPartialValuation, BddVariable, BddVariableSet};
use biodivine_lib_param_bn::{BinaryOp, FnUpdate, VariableId};
use itertools::Itertools;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::{Display, Formatter};
use z3::ast::{Bool, Int};

/// A simple struct that represents an "integer function" by listing, for each output level, a
/// disjunction of cubes (a DNF; a cube is a conjunction of atoms). Note that the lists of cubes
/// are not necessarily exclusive and the output is the highest level that matches the input.
#[derive(Clone, Hash, PartialEq, Eq, Debug)]
pub struct IntFunction {
    pub signature: (Vec<AstType>, AstType),
    /// The cubes of each output level.
    pub terms: BTreeMap<u32, Vec<Vec<IntAtom>>>,
}

impl IntFunction {
    /// Remove the default output level (zero) from the function, simplifying its description.
    pub fn drop_default_output_level(&mut self) {
        self.terms.remove(&0);
    }

    /// Remove duplicate cubes from this [`IntFunction`] and ensure all cubes list atoms
    /// in an increasing order. A level with an empty cube (always true) keeps only that cube.
    pub fn remove_duplicates(&mut self) {
        for cubes in self.terms.values_mut() {
            // Sort the atoms first, so that cubes differing only in their order are duplicates.
            let deduplicated = cubes
                .drain(..)
                .map(|mut cube| {
                    cube.sort();
                    cube
                })
                .collect::<BTreeSet<_>>();

            // Keep the empty cube (always true) if it is present, otherwise the whole dedup list
            *cubes = if deduplicated.contains(&Vec::new()) {
                vec![Vec::new()]
            } else {
                Vec::from_iter(deduplicated)
            };
        }
    }

    /// At every output level, remove each cube whose atoms include all atoms of another cube of
    /// the level (it implies that cube). If there are two equal cubes, the first is kept. The
    /// disjunction does not change semantically, but the function expression is simplified.
    ///
    /// Atoms are compared syntactically, except on Boolean arguments, which are compared by the
    /// value they allow: `x >= 1` and `x == 1` are the same atom, and so are `x <= 0` and `x == 0`.
    /// A cube that is kept keeps its own atoms.
    pub fn remove_subsumed_cubes(&mut self, argument_domains: &[(u32, u32)]) {
        for cubes in self.terms.values_mut() {
            Self::remove_subsumed(cubes, argument_domains);
        }
    }

    /// [`Self::remove_subsumed_cubes`] for one list of cubes (e.g. DNF at one output level).
    fn remove_subsumed(cubes: &mut Vec<Vec<IntAtom>>, argument_domains: &[(u32, u32)]) {
        // The atom as compared: a Boolean argument only keeps the value it allows.
        let key = |atom: &IntAtom| {
            if argument_domains[atom.arg_index] != (0, 1) {
                return *atom;
            }
            match (atom.op, atom.val) {
                (GE, 1) | (EQ, 1) => IntAtom::eq(atom.arg_index, 1),
                (LE, 0) | (EQ, 0) => IntAtom::eq(atom.arg_index, 0),
                _ => *atom,
            }
        };

        // The cubes not implied by another one so far, with their keys. A new cube is dropped if a
        // kept one has a subset of its atoms (so of two equal cubes, the first is kept), and it
        // drops the kept cubes that have a strict superset of its atoms.
        let mut minimal: Vec<(BTreeSet<IntAtom>, Vec<IntAtom>)> = Vec::new();
        for cube in cubes.drain(..) {
            let atoms = cube.iter().map(key).collect::<BTreeSet<_>>();
            let is_implied = minimal
                .iter()
                .any(|(other, _)| other.len() <= atoms.len() && other.is_subset(&atoms));
            if is_implied {
                continue;
            }
            minimal.retain(|(other, _)| !(atoms.len() < other.len() && atoms.is_subset(other)));
            minimal.push((atoms, cube));
        }
        *cubes = minimal.into_iter().map(|(_, cube)| cube).collect();
    }

    /// Eliminate all atoms that are universally true assuming the specified argument
    /// only falls within the given range of values.
    ///
    /// Note that this operation can also leave the function with many duplicated cubes
    /// (since multiple cubes simplify to the same cubes). These can be explicitly
    /// removed using [`Self::remove_duplicates`].
    pub fn clamp_argument(&mut self, arg_index: usize, domain: (u32, u32)) {
        for cubes in self.terms.values_mut() {
            for cube in cubes.iter_mut() {
                cube.retain(|atom| {
                    if atom.arg_index == arg_index {
                        // x >= min >= val || x <= max <= val
                        !(atom.op == GE && domain.0 >= atom.val
                            || atom.op == LE && domain.1 <= atom.val)
                    } else {
                        true
                    }
                })
            }
        }
    }

    /// Replace equality atoms of monotone arguments with inequalities reflecting the fact
    /// that each input combination with higher (or lower) values must also produce
    /// the same result.
    ///
    /// **Important:** Currently, the function assumes all atoms of the provided argument
    /// must be equalities.
    pub fn relax_monotone_argument(&mut self, arg_index: usize, monotonicity: Monotonicity) {
        for cubes in self.terms.values_mut() {
            for cube in cubes.iter_mut() {
                for atom in cube.iter_mut() {
                    if atom.arg_index != arg_index {
                        continue;
                    }
                    assert_eq!(atom.op, EQ);
                    match monotonicity {
                        // Change x = val to x >= val:
                        Positive => atom.op = GE,
                        // Change x = val to x <= val;
                        Negative => atom.op = LE,
                    }
                }
            }
        }
    }

    /// Apply [`Self::relax_monotone_argument`] to every argument in `monotone_arguments`, so
    /// that a function decoded from points is also defined on the points its monotonicity
    /// implies. Same restrictions apply as for [`Self::relax_monotone_argument`].
    ///
    /// **The decoded points must be monotone**, otherwise the highest matching level wins and
    /// the function disagrees with the model: e.g. `f(0) = 1`, `f(1) = 0` with a positive
    /// argument relax to `1 <- x >= 0`, `0 <- x >= 1`, which decodes `f(1) = 1`. Eager and
    /// quantified monotonicity ensure monotone points before solving, lazy monotonicity only in
    /// its `post_check`. So decode after all post-checks (as the CLI does), or from an extension
    /// that runs after lazy monotonicity (as CEGAR extensions do).
    pub fn relax_monotone_arguments(&mut self, monotone_arguments: &BTreeMap<usize, Monotonicity>) {
        for (arg_index, monotonicity) in monotone_arguments {
            self.relax_monotone_argument(*arg_index, *monotonicity);
        }
    }

    /// The value of this function at the point `args`: the highest output level with a matching
    /// cube, else `0` (the semantics of [`Self::rules`] and [`Self::to_typed_ast`]). For tests.
    #[cfg(test)]
    pub(crate) fn evaluate(&self, args: &[u32]) -> u32 {
        let matches = |atom: &IntAtom| match atom.op {
            LE => args[atom.arg_index] <= atom.val,
            GE => args[atom.arg_index] >= atom.val,
            EQ => args[atom.arg_index] == atom.val,
        };
        self.terms
            .iter()
            .rev()
            .find(|(_, cubes)| cubes.iter().any(|cube| cube.iter().all(matches)))
            .map_or(0, |(level, _)| *level)
    }

    /// This function applied to `args` as an SMT expression: the highest output level with a
    /// matching cube, else `0` / `false` (the semantics of [`Self::rules`]). Used to put a
    /// decoded candidate function into a formula (see [`crate::smt_solver::utils::specialize_formula`]).
    /// Level-0 cubes do not change the value, so the function need not be finalized first.
    ///
    /// # Panics
    ///
    /// `args` must match the argument types of the signature.
    pub fn to_typed_ast(&self, args: &[TypedAst]) -> TypedAst {
        assert_eq!(
            args.len(),
            self.signature.0.len(),
            "Precondition violation: Wrong number of arguments."
        );
        let condition = |cubes: &Vec<Vec<IntAtom>>| {
            let cubes = cubes
                .iter()
                .map(|cube| Bool::and(&Vec::from_iter(cube.iter().map(|it| it.to_bool(args)))))
                .collect::<Vec<_>>();
            Bool::or(&cubes)
        };
        let levels = self.terms.iter().filter(|(level, _)| **level > 0);
        match self.signature.1 {
            // True iff some cube of a non-zero level matches.
            AstType::Bool => Bool::or(&Vec::from_iter(levels.map(|(_, it)| condition(it)))).into(),
            // An `ite` chain built from the lowest level, so the highest level is checked first.
            AstType::Int => levels
                .fold(Int::from_u64(0), |value, (level, cubes)| {
                    condition(cubes).ite(&Int::from_u64(u64::from(*level)), &value)
                })
                .into(),
        }
    }

    /// Convert this [`IntFunction`] to [`FnUpdate`] assuming all arguments and output of this
    /// function is Boolean.
    pub fn as_update_function(&self, args: &[VariableId]) -> Result<FnUpdate, anyhow::Error> {
        if self.signature.1 != AstType::Bool {
            anyhow::bail!("Conversion to `FnUpdate` failed: the function is not boolean.");
        }
        for arg in self.signature.0.iter() {
            if *arg != AstType::Bool {
                anyhow::bail!("Conversion to `FnUpdate` failed: the function is not boolean.");
            }
        }
        if args.len() != self.signature.0.len() {
            anyhow::bail!(
                "Expected {} arguments but got {}.",
                self.signature.0.len(),
                args.len()
            );
        }

        let Some(cubes) = self.terms.get(&1) else {
            // This is a constant zero function:
            return Ok(FnUpdate::mk_false());
        };

        let cubes = cubes
            .iter()
            .map(|cube| {
                let cube = cube
                    .iter()
                    .map(|atom| {
                        let var = args[atom.arg_index];
                        let var = FnUpdate::mk_var(var);
                        assert!(atom.val == 0 || atom.val == 1);
                        if atom.val == 0 {
                            match atom.op {
                                LE | EQ => var.negation(), // x <= 0 = !x, x == 0 = !x
                                GE => FnUpdate::mk_true(), // x >= 0 = 1
                            }
                        } else {
                            match atom.op {
                                LE => FnUpdate::mk_true(), // x <= 1 = 1
                                GE | EQ => var,            // x >= 1 = x, x == 1 = x
                            }
                        }
                    })
                    .collect::<Vec<_>>();
                FnUpdate::mk_conjunction(&cube)
            })
            .collect::<Vec<_>>();

        Ok(FnUpdate::mk_disjunction(&cubes))
    }

    /// Return true if the function is Boolean, meaning it returns a Bool and all of its
    /// arguments are Bools.
    pub fn is_boolean(&self) -> bool {
        if self.signature.1 != AstType::Bool {
            return false;
        }
        if self.signature.0.iter().any(|it| *it != AstType::Bool) {
            return false;
        }
        true
    }

    /// Convert this [`IntFunction`] into a [`Bdd`] using anonymous variables matching the function
    /// arity. The conversion only works if the function is Boolean (panics otherwise).
    pub fn as_bdd(&self) -> (BddVariableSet, Bdd) {
        if !self.is_boolean() {
            panic!("Precondition violation: the function is not boolean.");
        }

        // Build BDD context:
        let arity = u16::try_from(self.signature.0.len()).unwrap();
        let bdd_ctx = BddVariableSet::new_anonymous(arity);

        // Build the BDD from the current DNF representation:
        let mut dnf = Vec::new();
        if let Some(mut cubes) = self.terms.get(&1).cloned() {
            Self::remove_subsumed(&mut cubes, &vec![(0, 1); self.signature.0.len()]);
            'cubes: for cube in cubes {
                let mut valuation = BddPartialValuation::empty();
                for atom in cube.iter() {
                    let bdd_var = BddVariable::from_index(atom.arg_index);
                    match (atom.op, atom.val) {
                        // `>= 1`, `== 1` are positive checks
                        (GE, 1) | (EQ, 1) => valuation[bdd_var] = Some(true),
                        // `<= 0`, `== 0` are negative checks
                        (LE, 0) | (EQ, 0) => valuation[bdd_var] = Some(false),
                        // `>= 0`, `<= 1`, `<= x[>1]` are tautologies
                        (GE, 0) | (LE, 1) | (LE, _) => continue,
                        // `>= x[>1]`, `== x[>1] is a contradiction (skip the whole cube because it is UNSAT)
                        (GE, _) | (EQ, _) => continue 'cubes,
                    }
                }
                dnf.push(valuation);
            }
        }

        // And convert it into a BDD:
        let bdd = bdd_ctx.mk_dnf(&dnf);
        (bdd_ctx, bdd)
    }

    /// Create a [`IntFunction`] based on the given fully specified [`FnUpdate`]. Because
    /// [`FnUpdate`] does not have explicitly ordered arguments (or argument types), argument
    /// signatures must be also provided. The output of the function itself is always Boolean.
    ///
    pub fn from_update_function(
        expression: &FnUpdate,
        arg_signatures: &[(VariableId, AstType)],
    ) -> Self {
        // **First step:** Convert the expression into DNF via a BDD.

        // The BDD variables correspond exactly to the function arguments, given
        // by the `arg_signatures` list.

        let arg_count =
            u16::try_from(arg_signatures.len()).expect("Argument count must fit into `u16`.");
        let bdd_vars = BddVariableSet::new_anonymous(arg_count);

        // Each `VariableId` maps to an argument index given by `arg_signatures`:
        let bdd_var_map = arg_signatures
            .iter()
            .enumerate()
            .map(|(id, (var, _))| (*var, id))
            .collect::<HashMap<_, _>>();

        fn build(
            expression: &FnUpdate,
            bdd_vars: &BddVariableSet,
            bdd_var_map: &HashMap<VariableId, usize>,
        ) -> Bdd {
            match expression {
                FnUpdate::Const(value) => {
                    if *value {
                        bdd_vars.mk_true()
                    } else {
                        bdd_vars.mk_false()
                    }
                }
                FnUpdate::Var(var) => {
                    let bdd_var = bdd_var_map
                        .get(var)
                        .unwrap_or_else(|| panic!("Missing signature for `{var}`."));
                    bdd_vars.mk_var(BddVariable::from_index(*bdd_var))
                }
                FnUpdate::Param(_, _) => panic!("Expression must not contain parameters."),
                FnUpdate::Not(inner) => build(inner, bdd_vars, bdd_var_map).not(),
                FnUpdate::Binary(op, left, right) => {
                    let left = build(left, bdd_vars, bdd_var_map);
                    let right = build(right, bdd_vars, bdd_var_map);
                    match op {
                        BinaryOp::And => left.and(&right),
                        BinaryOp::Or => left.or(&right),
                        BinaryOp::Xor => left.xor(&right),
                        BinaryOp::Iff => left.iff(&right),
                        BinaryOp::Imp => left.imp(&right),
                    }
                }
            }
        }

        let bdd = build(expression, &bdd_vars, &bdd_var_map);
        let dnf = bdd.to_optimized_dnf();

        // **Second step:** Convert the DNF into `IntFunction` cubes.

        let mut cubes = Vec::new();
        for valuation in dnf {
            let cube = valuation
                .to_values()
                .into_iter()
                .map(|(bdd_var, value)| {
                    if value {
                        IntAtom::ge(bdd_var.to_index(), 1)
                    } else {
                        IntAtom::le(bdd_var.to_index(), 0)
                    }
                })
                .collect::<Vec<_>>();
            cubes.push(cube);
        }

        let args = arg_signatures.iter().map(|(_, b)| *b).collect::<Vec<_>>();
        IntFunction {
            signature: (args, AstType::Bool),
            terms: BTreeMap::from_iter([(1, cubes)]),
        }
    }
}

/// A comparison operator enum used to represent inequalities in [`IntAtom`].
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum CmpOp {
    LE, // <=
    GE, // >=
    EQ, // ==
}

/// A single inequality between a function argument and a constant value.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub struct IntAtom {
    pub arg_index: usize,
    pub op: CmpOp,
    pub val: u32,
}

impl IntAtom {
    pub fn le(arg_index: usize, val: u32) -> IntAtom {
        IntAtom {
            arg_index,
            op: LE,
            val,
        }
    }

    pub fn ge(arg_index: usize, val: u32) -> IntAtom {
        IntAtom {
            arg_index,
            op: GE,
            val,
        }
    }

    /// This atom as a formula over the arguments `args` (for [`IntFunction::to_typed_ast`]).
    /// A `Bool` argument is read as `0` / `1`, e.g., `x >= 1` is `x` and `x <= 1` is `true`.
    fn to_bool(self, args: &[TypedAst]) -> Bool {
        let value = Int::from_u64(u64::from(self.val));
        match &args[self.arg_index] {
            TypedAst::Int(arg) => match self.op {
                LE => arg.le(&value),
                GE => arg.ge(&value),
                EQ => arg.eq(&value),
            },
            TypedAst::Bool(arg) => {
                // The values of `arg` (`0`, `1`) that satisfy the atom.
                let (zero, one) = match self.op {
                    LE => (true, self.val >= 1),
                    GE => (self.val == 0, self.val <= 1),
                    EQ => (self.val == 0, self.val == 1),
                };
                match (zero, one) {
                    (true, true) => Bool::from_bool(true),
                    (false, true) => arg.clone(),
                    (true, false) => arg.not(),
                    (false, false) => Bool::from_bool(false),
                }
            }
        }
    }

    /// The atom with its argument named `arg_names[arg_index]` (e.g., `a <= 0`).
    pub fn fmt_named<S: AsRef<str>>(&self, arg_names: &[S]) -> String {
        format!(
            "{} {} {}",
            arg_names[self.arg_index].as_ref(),
            self.op,
            self.val
        )
    }

    pub fn eq(arg_index: usize, val: u32) -> IntAtom {
        IntAtom {
            arg_index,
            op: EQ,
            val,
        }
    }
}

impl Display for CmpOp {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            LE => write!(f, "<="),
            GE => write!(f, ">="),
            EQ => write!(f, "=="),
        }
    }
}

impl Display for IntAtom {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "x_{} {} {}", self.arg_index, self.op, self.val)
    }
}

impl IntFunction {
    /// The rules of the function, one per output level from the highest (e.g., `1 <- (a <= 0)`),
    /// with argument `i` named `arg_names[i]`. Ends with `0 <- else` if level zero has no cubes.
    pub fn rules<S: AsRef<str>>(&self, arg_names: &[S]) -> impl Iterator<Item = String> {
        let default = (!self.terms.contains_key(&0)).then(|| "0 <- else".to_string());
        self.terms
            .iter()
            .rev()
            .map(|(out, cubes)| format!("{out} <- {}", fmt_condition(cubes, arg_names)))
            .chain(default)
    }
}

/// Format a disjunction of conjunctions of atoms, e.g., `(a <= 0 & b >= 1) | (c == 2)`.
fn fmt_condition<S: AsRef<str>>(cubes: &[Vec<IntAtom>], arg_names: &[S]) -> String {
    cubes
        .iter()
        .map(|cube| {
            let atoms = cube
                .iter()
                .map(|atom| atom.fmt_named(arg_names))
                .join(" & ");
            format!("({atoms})")
        })
        .join(" | ")
}

impl Display for IntFunction {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        let arg_types = self.signature.0.iter().map(|it| it.to_string()).join(", ");
        writeln!(f, "f({arg_types}): {} {{ ", self.signature.1)?;
        let arg_names = (0..self.signature.0.len())
            .map(|i| format!("x_{i}"))
            .collect::<Vec<_>>();
        for (out, cubes) in self.terms.iter().rev() {
            writeln!(f, "\t{out} <- {};", fmt_condition(cubes, &arg_names))?;
        }
        if !self.terms.contains_key(&0) {
            writeln!(f, "\t0 <- else")?;
        }
        writeln!(f, "}}")?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{AstType, IntAtom, IntFunction};
    use std::collections::BTreeMap;

    #[test]
    fn remove_duplicates_sorts_before_deduplicating_and_keeps_empty_cubes_alone() {
        let (a, b) = (IntAtom::ge(0, 1), IntAtom::le(1, 0));
        let mut function = IntFunction {
            signature: (vec![AstType::Bool, AstType::Bool], AstType::Bool),
            terms: BTreeMap::from([
                // The same cube in two atom orders, plus a single-atom cube.
                (1, vec![vec![b, a], vec![a, b], vec![a]]),
                // An empty cube (always true) makes the other cubes redundant.
                (2, vec![vec![a], vec![], vec![b, a]]),
            ]),
        };
        function.remove_duplicates();
        assert_eq!(function.terms[&1], vec![vec![a], vec![a, b]]);
        assert_eq!(function.terms[&2], vec![Vec::<IntAtom>::new()]);
    }

    #[test]
    fn remove_subsumed_cubes_keeps_the_minimal_cubes() {
        let (a, b, c) = (IntAtom::eq(0, 1), IntAtom::eq(1, 0), IntAtom::ge(2, 2));
        let domains = [(0, 1), (0, 1), (0, 3)];
        // A cube can be subsumed by an earlier or a later one; of two equal cubes, the first is
        // kept. On a Boolean argument, `x >= 1` is the same atom as `x == 1`.
        let mut cubes = vec![
            vec![a, b],
            vec![a],
            vec![b, c],
            vec![a, b, c],
            vec![b, c],
            vec![IntAtom::ge(0, 1)],
        ];
        IntFunction::remove_subsumed(&mut cubes, &domains);
        assert_eq!(cubes, vec![vec![a], vec![b, c]]);

        // The empty cube (always true) subsumes everything else.
        let mut cubes = vec![vec![a], vec![], vec![b, c]];
        IntFunction::remove_subsumed(&mut cubes, &domains);
        assert_eq!(cubes, vec![Vec::<IntAtom>::new()]);
    }
}
