use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::utils::{Monotonicity, check_is_supported_scalar};
use anyhow::bail;
use std::collections::BTreeMap;
use z3::FuncDecl;

/// Information about one uninterpreted function: its declaration, the domains of its
/// arguments and output, and its monotone arguments.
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
}

impl FunctionData {
    /// Create the data of `symbol`, with no monotone arguments yet.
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
    /// Repeating the same polarity is a no-op.
    ///
    /// # Errors
    ///
    /// Fails if `arg_index` is not valid for this function, or if the argument is already marked
    /// with a different polarity.
    pub fn set_monotonicity(
        &mut self,
        arg_index: usize,
        monotonicity: Monotonicity,
    ) -> anyhow::Result<()> {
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
