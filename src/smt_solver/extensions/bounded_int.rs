use crate::smt_solver::SolverExtension;
use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::utils::extract_int_functions;
use anyhow::{anyhow, bail};
use linked_hash_set::LinkedHashSet;
use log::info;
use std::collections::BTreeMap;
use z3::ast::{Ast, Bool, Int};
use z3::{FuncDecl, SortKind};

/// Solver extension that tracks uninterpreted `Int` functions (including zero-arity constants)
/// and eagerly asserts that each observed application stays within a declared `[min, max]` domain.
///
/// All Int functions have to be declared using `declare_int` before first use unless `allow_undeclared`
/// is `true`.
///
/// Implements the following `SolverExtension` methods:
/// - `on_assert`: Collects new occurrences of `Int` functions.
/// - `on_soft_assert`: Same as `on_assert` for soft assertions.
/// - `pre_check`: Eagerly generates all bound assertions for each newly collected function occurrence.
///
/// TODO: No bounds for occurances under quantifiers are asserted. Is that correct?
#[derive(Debug)]
pub struct BoundedIntExtension {
    /// Indicates whether it is allowed to use undeclared functions. If `false`, every `Int`
    /// uninterpreted function has to be declared before first use.
    allow_undeclared: bool,
    declarations: BTreeMap<FunctionName, Option<(u32, u32)>>,
    /// Occurrences of a function for which the bounds are already asserted,
    /// meaning there is no need to repeat the assertion.
    occurrences_asserted: BTreeMap<FunctionName, LinkedHashSet<Int>>,
    /// Occurrences of a function for which the bounds were not yet asserted,
    /// meaning there is a need to assert the bounds before the next check.
    occurrences_to_assert: BTreeMap<FunctionName, LinkedHashSet<Int>>,
}

impl BoundedIntExtension {
    pub fn new(allow_undeclared: bool) -> Self {
        BoundedIntExtension {
            allow_undeclared,
            declarations: Default::default(),
            occurrences_asserted: Default::default(),
            occurrences_to_assert: Default::default(),
        }
    }

    /// Create an extension that rejects every undeclared `Int` function.
    pub fn new_strict() -> Self {
        Self::new(false)
    }

    pub fn declare_int(
        &mut self,
        f: &FuncDecl,
        domain: Option<(u32, u32)>,
    ) -> Result<(), anyhow::Error> {
        if f.name().as_str() == "Int" {
            // Users should not add assertions about integer value. Currently, I am not aware
            // of any better way to identify whether `f` is an integer value or actual
            // uninterpreted function.
            bail!("You seem to be asserting that a constant value is a bounded `Int`.");
        }

        if f.range() != SortKind::Int {
            bail!(
                "Cannot declare bounds for non-`Int` function `{}`.",
                f.name()
            );
        }

        if let Some((min, max)) = domain
            && min > max
        {
            bail!(
                "Invalid `Int` domain for `{}`: min (`{min}`) is greater than max (`{max}`).",
                f.name()
            );
        }

        // Check that this is not a duplicate declaration:
        if let Some(existing) = self.declarations.get(&f.name()) {
            return if *existing != domain {
                Err(anyhow!(
                    "Cannot redefine existing `Int` named `{}`",
                    f.name()
                ))
            } else {
                Ok(())
            };
        };

        // Once a symbol has already been used, its domain must not be restricted ex-post.
        // Late unbounded declarations are still allowed (they do not restrict anything).
        if domain.is_some() && self.has_seen(&f.name()) {
            bail!(
                "Cannot restrict domain of already used `Int` function `{}`.",
                f.name()
            );
        }

        // Add the declaration:
        self.declarations.insert(f.name(), domain);

        Ok(())
    }

    /// Declared `[min, max]` domains for uninterpreted `Int` functions.
    ///
    /// `None` as the map value means the function was declared without a finite domain.
    pub fn declared_int_domains(&self) -> &BTreeMap<String, Option<(u32, u32)>> {
        &self.declarations
    }

    /// Check if a function has already been seen.
    fn has_seen(&self, name: &str) -> bool {
        self.occurrences_asserted.contains_key(name)
            || self.occurrences_to_assert.contains_key(name)
    }
}

impl Default for BoundedIntExtension {
    fn default() -> Self {
        Self::new_strict()
    }
}

impl SolverExtension for BoundedIntExtension {
    fn pre_check(&mut self) -> anyhow::Result<Vec<Bool>> {
        // Create bound assertions for all occurrences in `occurrences_to_assert` and move
        // them to `occurrences_asserted` so that a later `on_assert` (including the bound
        // assertions themselves) does not queue the same occurrences again.
        let to_assert = std::mem::take(&mut self.occurrences_to_assert);
        let mut new_bound_assertions = Vec::new();
        for (name, int_functions) in to_assert {
            let domain = self.declarations.get(&name);
            if domain.is_none() && !self.allow_undeclared {
                // Undeclared and user requested this to be an error.
                bail!("Cannot use undeclared `Int` function `{name}`.");
            } else if let Some(Some((min, max))) = domain {
                for int_function in &int_functions {
                    new_bound_assertions.push(int_function.le(Int::from_u64(u64::from(*max))));
                    new_bound_assertions.push(int_function.ge(Int::from_u64(u64::from(*min))));
                }
            } // else: The function is declared but unbounded.
            // Undeclared functions are otherwise skipped.

            self.occurrences_asserted
                .entry(name)
                .or_default()
                .extend(int_functions);
        }
        if !new_bound_assertions.is_empty() {
            info!(
                "Bounded ints: {} domain bound(s) asserted.",
                new_bound_assertions.len()
            );
        }
        Ok(new_bound_assertions)
    }

    fn on_assert(&mut self, formula: &Bool) -> anyhow::Result<()> {
        // Mark every new occurrence of any `Int` function that appears in the assertion.
        for int_function in extract_int_functions(formula) {
            let name = int_function.decl().name();
            if !self.declarations.contains_key(&name) && !self.allow_undeclared {
                // Undeclared and user requested this to be an error.
                bail!("Cannot use undeclared `Int` function `{name}`.");
            }

            let already_asserted = self
                .occurrences_asserted
                .get(&name)
                .is_some_and(|set| set.contains(&int_function));
            if already_asserted {
                continue;
            }

            self.occurrences_to_assert
                .entry(name)
                .or_default()
                .insert(int_function);
        }
        Ok(())
    }

    fn on_soft_assert(
        &mut self,
        formula: &Bool,
        _class: u32,
        _weight: &num_rational::BigRational,
    ) -> anyhow::Result<()> {
        // TODO: Add conditional bound assertions for soft assertions instead?
        //       Currently, even if the soft assertion strategy is `IGNORED`, the occurrences in
        //       the formula still gets hard bounds asserted (which is still correct but maybe inefficient).
        self.on_assert(formula)
    }
}

#[cfg(test)]
mod test {
    use crate::smt_solver::extensions::bounded_int::BoundedIntExtension;
    use crate::smt_solver::{SoftConstraintStrategy, Solver};
    use z3::ast::{Bool, Int};
    use z3::{FuncDecl, Sort};

    fn mk_x() -> FuncDecl {
        FuncDecl::new("x", &[], &Sort::int())
    }

    fn mk_f() -> FuncDecl {
        let bool_sort = Sort::bool();
        let int_sort = Sort::int();
        FuncDecl::new("f", &[&bool_sort], &int_sort)
    }

    fn x_const() -> Int {
        mk_x().apply(&[]).as_int().expect("x is an Int constant")
    }

    #[test]
    fn test_simple_sat() -> anyhow::Result<()> {
        let mut extension = BoundedIntExtension::default();
        extension.declare_int(&mk_x(), Some((0, 1)))?;

        let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![Box::new(extension)])?;

        let x = x_const();
        // With bounds `[0, 1]`, `x != 0` is still satisfiable (`x = 1`).
        solver.assert(&x.eq(Int::from_u64(0)).not())?;

        let model = solver.check()?.expect("query should be SAT");
        let value = model
            .eval(&x, true)
            .expect("model must assign x")
            .as_u64()
            .expect("x must be a numeral");
        assert_eq!(value, 1);
        Ok(())
    }

    #[test]
    fn test_simple_not_sat() -> anyhow::Result<()> {
        let mut extension = BoundedIntExtension::default();
        extension.declare_int(&mk_x(), Some((0, 1)))?;

        let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![Box::new(extension)])?;

        let x = x_const();
        // Without bounds this is SAT, but `x >= 2` is outside `[0, 1]`.
        solver.assert(&x.ge(Int::from_u64(2)))?;

        let model = solver.check()?;
        assert!(model.is_none(), "Model: {model:?}");
        Ok(())
    }

    #[test]
    fn test_function_application_not_sat() -> anyhow::Result<()> {
        let mut extension = BoundedIntExtension::default();
        extension.declare_int(&mk_f(), Some((0, 2)))?;
        let mut solver = Solver::new(SoftConstraintStrategy::FORBIDDEN, vec![Box::new(extension)])?;

        // Prepare the boolean arguments and function applications.
        let tt = Bool::from_bool(true);
        let ff = Bool::from_bool(false);
        let f_false = mk_f().apply(&[&ff]).as_int().expect("f returns Int");
        let f_true = mk_f().apply(&[&tt]).as_int().expect("f returns Int");

        // `f(false) = 0` is within `[0, 2]`, so it should be satisfiable.
        solver.assert(&f_false.eq(Int::from_u64(0)))?;
        let model = solver.check()?;
        assert!(model.is_some(), "Model: {model:?}");
        let f_false_value = model.unwrap().eval(&f_false, true).unwrap();
        assert_eq!(f_false_value.as_u64().unwrap(), 0);

        // `f(true) = 3` is outside `[0, 2]`, so it should make it unsatisfiable.
        solver.assert(&f_true.eq(Int::from_u64(3)))?;
        let model = solver.check()?;
        assert!(model.is_none(), "Model: {model:?}");
        Ok(())
    }
}
