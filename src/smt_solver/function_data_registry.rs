use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::utils::{Monotonicity, check_is_supported_scalar};
use crate::smt_solver::{FnSpec, MonotoneFnSpec};
use anyhow::bail;
use linked_hash_set::LinkedHashSet;
use std::collections::BTreeMap;
use z3::{FuncDecl, SortKind};

/// Information about one uninterpreted function: its declaration, the domains of its
/// arguments and output, its monotone arguments, and its subspace specifications.
///
/// It is complete before the first assertion. Collected function applications change
/// while solving and are thus tracked separately.
#[derive(Debug)]
pub struct FunctionData {
    symbol: FuncDecl,
    // Internal copy of the name so that we don't need to copy it for every check.
    name: String,
    argument_domains: Vec<(u32, u32)>,
    output_domain: (u32, u32),
    monotone_arguments: BTreeMap<usize, Monotonicity>,
    // Unique, in insertion order, with the precomputed relaxed variants for
    // `monotone_arguments` (which cannot change once a specification is added, so two entries
    // are equal exactly if their original specifications are).
    specifications: LinkedHashSet<MonotoneFnSpec>,
}

impl FunctionData {
    /// Create the data of `symbol`, with no monotone arguments and no specifications yet.
    ///
    /// # Errors
    ///
    /// Fails if `argument_domains` does not match the arity of `symbol`, or if its sorts are
    /// not supported (`Bool` and `Int`).
    pub fn new(
        symbol: FuncDecl,
        argument_domains: Vec<(u32, u32)>,
        output_domain: (u32, u32),
    ) -> anyhow::Result<Self> {
        let name = symbol.name();

        // Check that the domains match the arity of the function and are supported.
        if argument_domains.len() != symbol.arity() {
            bail!(
                "Function `{name}` has arity `{}`, but `{}` argument domains were given.",
                symbol.arity(),
                argument_domains.len()
            );
        }
        check_is_supported_scalar(symbol.range())?;
        for i in 0..symbol.arity() {
            let domain = symbol
                .domain(i)
                .expect("Correctness violation: Argument must exist");
            check_is_supported_scalar(domain)?;
        }

        Ok(FunctionData {
            symbol,
            name,
            argument_domains,
            output_domain,
            monotone_arguments: BTreeMap::new(),
            specifications: LinkedHashSet::new(),
        })
    }

    pub fn symbol(&self) -> &FuncDecl {
        &self.symbol
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// The `[min, max]` domain of each argument.
    pub fn argument_domains(&self) -> &[(u32, u32)] {
        &self.argument_domains
    }

    /// The `[min, max]` domain of the output.
    pub fn output_domain(&self) -> (u32, u32) {
        self.output_domain
    }

    /// Arguments that are marked as (positively or negatively) monotone.
    pub fn monotone_arguments(&self) -> &BTreeMap<usize, Monotonicity> {
        &self.monotone_arguments
    }

    /// Mark argument `arg_index` as positively or negatively monotone.
    ///
    /// All monotone arguments must be marked before the first specification is added
    /// ([`Self::add_specification`]); until then, repeating the same polarity is a no-op.
    ///
    /// # Errors
    ///
    /// Fails if `arg_index` is not valid for this function, if the argument is already marked
    /// with a different polarity, or if the function already has a specification.
    pub fn set_monotonicity(
        &mut self,
        arg_index: usize,
        monotonicity: Monotonicity,
    ) -> anyhow::Result<()> {
        if !self.specifications.is_empty() {
            bail!(
                "Function `{}` already has a specification: all monotone arguments must be marked first.",
                self.name
            );
        }
        let arity = self.symbol.arity();
        if arg_index >= arity {
            bail!(
                "Invalid argument index `{arg_index}`: Function `{}` has arity `{arity}`",
                self.name
            );
        }

        if let Some(existing) = self.monotone_arguments.get(&arg_index)
            && *existing != monotonicity
        {
            bail!(
                "Argument `{arg_index}` of `{}` is already marked as `{existing:?}`.",
                self.name
            );
        }
        self.monotone_arguments.insert(arg_index, monotonicity);
        Ok(())
    }

    /// The subspace specifications of this function, in insertion order, each with its precomputed
    /// relaxed variants for the current `monotone_arguments`. This is *Boolean-only*: always empty
    /// for a function that is not Boolean (see [`Self::add_specification`]).
    pub fn specifications(&self) -> impl Iterator<Item = &MonotoneFnSpec> {
        self.specifications.iter()
    }

    /// Whether this function has at least one subspace specification.
    pub fn has_specifications(&self) -> bool {
        !self.specifications.is_empty()
    }

    /// Add a new function subspace specification. Adding the same specification again is a no-op.
    ///
    /// Its relaxed variants ([`MonotoneFnSpec`]) are computed here, once, from the monotone arguments
    /// marked so far. No monotone argument can be marked afterwards (see [`Self::set_monotonicity`]).
    ///
    /// # Errors
    ///
    /// Fails if this is not a Boolean function (specifications are currently *Boolean only*: every
    /// argument and the output must be `Bool`), or if the arity of `specification` is not the arity of
    /// this function.
    pub fn add_specification(&mut self, specification: FnSpec) -> anyhow::Result<()> {
        let arity = self.symbol.arity();
        let is_boolean = self.symbol.range() == SortKind::Bool
            && (0..arity).all(|i| self.symbol.domain(i) == Some(SortKind::Bool));
        if !is_boolean {
            bail!(
                "Function `{}` is not Boolean, so it cannot have a subspace specification.",
                self.name
            );
        }
        if specification.arity() != arity {
            bail!(
                "Function `{}` has arity `{arity}`, but the specification has `{}` arguments.",
                self.name,
                specification.arity()
            );
        }
        let specification = MonotoneFnSpec::new(specification, &self.monotone_arguments);
        self.specifications.insert_if_absent(specification);
        Ok(())
    }
}

/// Wrapper around a [`BTreeMap`] of [`FunctionData`] of uninterpreted functions, by name.
///
/// Filled before the solver is built, then shared read-only (behind an `Rc`) by the extensions
/// and decoders that need it, so nothing can be registered after the first assertion.
#[derive(Debug, Default)]
pub struct FunctionDataRegistry {
    functions: BTreeMap<FunctionName, FunctionData>,
}

impl FunctionDataRegistry {
    /// Add the data of one function.
    ///
    /// # Errors
    ///
    /// Fails if a function of the same name is already declared.
    pub fn declare(&mut self, data: FunctionData) -> anyhow::Result<()> {
        if self.functions.contains_key(data.name()) {
            bail!("Function `{}` is already declared.", data.name());
        }
        self.functions.insert(data.name().to_string(), data);
        Ok(())
    }

    pub fn get(&self, name: &str) -> Option<&FunctionData> {
        self.functions.get(name)
    }

    pub fn get_mut(&mut self, name: &str) -> Option<&mut FunctionData> {
        self.functions.get_mut(name)
    }

    /// All declared functions, ordered by name.
    pub fn functions(&self) -> impl Iterator<Item = &FunctionData> {
        self.functions.values()
    }

    /// The declared functions with at least one monotone argument, ordered by name.
    pub fn monotone_functions(&self) -> impl Iterator<Item = &FunctionData> {
        self.functions()
            .filter(|it| !it.monotone_arguments.is_empty())
    }

    /// Whether the named function has at least one monotone argument.
    pub fn has_monotone_arguments(&self, name: &str) -> bool {
        self.get(name)
            .is_some_and(|it| !it.monotone_arguments.is_empty())
    }
}

#[cfg(test)]
mod tests {
    use super::FunctionData;
    use crate::smt_solver::FnSpec;
    use crate::smt_solver::utils::Monotonicity;
    use z3::ast::Bool;
    use z3::{FuncDecl, Sort};

    /// The data of a function `f` with one argument of the given sort and a `Bool` output.
    fn mk_function(argument: &Sort) -> FunctionData {
        let f = FuncDecl::new("f", &[argument], &Sort::bool());
        FunctionData::new(f, vec![(0, 1)], (0, 1)).unwrap()
    }

    /// A specification of a function with one argument, over bounds named after `name`.
    fn mk_spec(name: &str) -> FnSpec {
        let bound = |kind: &str| Bool::new_const(format!("{name}_{kind}"));
        FnSpec::new(
            vec![(bound("low"), bound("high"))],
            (bound("out_low"), bound("out_high")),
        )
    }

    #[test]
    fn specifications_are_stored_once() {
        let mut f = mk_function(&Sort::bool());
        f.add_specification(mk_spec("a")).unwrap();
        f.add_specification(mk_spec("b")).unwrap();
        f.add_specification(mk_spec("a")).unwrap();
        assert_eq!(f.specifications().count(), 2);
    }

    #[test]
    fn monotone_arguments_come_before_specifications() {
        let mut f = mk_function(&Sort::bool());
        f.set_monotonicity(0, Monotonicity::Positive).unwrap();
        f.add_specification(mk_spec("a")).unwrap();
        assert!(f.set_monotonicity(0, Monotonicity::Positive).is_err());
    }

    #[test]
    fn invalid_specifications_are_rejected() {
        // A specification without arguments for a function with one argument.
        let mut f = mk_function(&Sort::bool());
        let no_arguments = FnSpec::new(vec![], (Bool::new_const("l"), Bool::new_const("h")));
        assert!(f.add_specification(no_arguments).is_err());

        // A function with an `Int` argument.
        let mut g = mk_function(&Sort::int());
        assert!(g.add_specification(mk_spec("a")).is_err());
    }
}
