use crate::smt_solver::extensions::monotonicity::Monotonicity;
use crate::smt_solver::utils::check_is_supported_scalar;
use anyhow::bail;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use z3::FuncDecl;

/// Prescribes that a specific uninterpreted function must be either positively or negatively
/// monotone in one of its arguments.
///
/// Two functions are considered equal when they have the same name; incompatible declarations
/// (same name, but different domain/range produce panics). Furthermore, the function domain and
/// range types must be supported (currently `Bool` and `Int` are supported).
///
/// This is the registration-facing type. Solver extensions accumulate these into
/// [`FunctionMonotonicity`].
///
/// TODO:
///   Maybe we should extract `(symbol, name)` to some "typed declaration" type, because this
///   pattern will probably appear somewhere else in the code too. If we ever do that, we could
///   probably get rid of (or rather refactor) some of the existing helper functions, such as
///   `extract_function_type_signature`, because that "typed declaration" would have guaranteed
///   known domain and range types.
#[derive(Debug)]
pub struct MonotonicityConstraint {
    pub symbol: FuncDecl,
    // Internal copy of the name so that we don't need to copy it for every check.
    pub name: String,
    pub arg_index: usize,
    pub is_positive: bool,
}

impl MonotonicityConstraint {
    /// Create a new one-argument monotonicity constraint.
    ///
    /// # Errors
    ///
    /// The operation can fail if the argument index is not valid for the given function symbol,
    /// or if the domain and range of the function contain unsupported types.
    pub fn new(symbol: FuncDecl, arg_index: usize, is_positive: bool) -> anyhow::Result<Self> {
        let name = symbol.name();
        let arity = symbol.arity();

        if arg_index >= arity {
            bail!("Invalid argument index `{arg_index}`: Function `{name}` has arity `{arity}`");
        }

        check_function_sorts(&symbol)?;

        Ok(MonotonicityConstraint {
            symbol,
            name,
            arg_index,
            is_positive,
        })
    }

    pub fn symbol(&self) -> &FuncDecl {
        &self.symbol
    }

    pub fn into_symbol(self) -> FuncDecl {
        self.symbol
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// Return the affected argument index. It is guaranteed that the index is valid for the
    /// affected function declaration.
    pub fn arg_index(&self) -> usize {
        self.arg_index
    }

    pub fn is_positive(&self) -> bool {
        self.is_positive
    }

    pub fn monotonicity(&self) -> Monotonicity {
        if self.is_positive {
            Monotonicity::Positive
        } else {
            Monotonicity::Negative
        }
    }

    /// If the given constraint uses the same name, ensure that the arity and types of all
    /// symbols are compatible.
    ///
    /// TODO: We might want to turn this off in release mode if it turns out to affect performance?
    pub fn check_compatibility(&self, other: &MonotonicityConstraint) {
        check_same_name_compatible(&self.name, &self.symbol, &other.name, &other.symbol);
    }
}

impl PartialEq for MonotonicityConstraint {
    fn eq(&self, other: &Self) -> bool {
        self.check_compatibility(other);
        self.name.eq(&other.name)
            && self.arg_index.eq(&other.arg_index)
            && self.is_positive.eq(&other.is_positive)
    }
}

impl Eq for MonotonicityConstraint {}

impl Hash for MonotonicityConstraint {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write(self.name.as_bytes());
        state.write_usize(self.arg_index);
        state.write_u8(u8::from(self.is_positive));
    }
}

impl PartialOrd for MonotonicityConstraint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for MonotonicityConstraint {
    fn cmp(&self, other: &Self) -> Ordering {
        self.check_compatibility(other);
        self.name
            .cmp(&other.name)
            .then(self.arg_index.cmp(&other.arg_index))
            .then(self.is_positive.cmp(&other.is_positive))
    }
}

/// Prescribes monotonicity of a specific uninterpreted function in a subset of its arguments.
///
/// Two functions are considered equal when they have the same name; incompatible declarations
/// (same name, but different domain/range produce panics). Furthermore, the function domain and
/// range types must be supported (currently `Bool` and `Int` are supported).
///
/// Note: This is (for now) only intended for uninterpreted functions; fully specified update
/// functions should be checked separately.
#[derive(Debug)]
pub struct FunctionMonotonicity {
    pub symbol: FuncDecl,
    // Internal copy of the name so that we don't need to copy it for every check.
    pub name: String,
    // Stores function arguments that are declared as monotone.
    pub monotone_arguments: BTreeMap<usize, Monotonicity>,
}

impl FunctionMonotonicity {
    /// Create a new monotonicity spec with no arguments marked as monotone yet.
    ///
    /// # Errors
    ///
    /// The operation can fail if the domain or range of the function contain unsupported types.
    pub fn new_unmarked(symbol: FuncDecl) -> anyhow::Result<Self> {
        Self::new(symbol, BTreeMap::new())
    }

    /// Create a new monotonicity spec with the given arguments already marked as monotone.
    ///
    /// # Errors
    ///
    /// The operation can fail if the domain or range of the function contain unsupported types,
    /// or if any marked argument index is not valid for the given function.
    pub fn new(
        symbol: FuncDecl,
        monotone_arguments: BTreeMap<usize, Monotonicity>,
    ) -> anyhow::Result<Self> {
        let name = symbol.name();
        let arity = symbol.arity();

        check_function_sorts(&symbol)?;

        for arg_index in monotone_arguments.keys() {
            if *arg_index >= arity {
                bail!(
                    "Invalid argument index `{arg_index}`: Function `{name}` has arity `{arity}`"
                );
            }
        }

        Ok(FunctionMonotonicity {
            symbol,
            name,
            monotone_arguments,
        })
    }

    pub fn symbol(&self) -> &FuncDecl {
        &self.symbol
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// Arguments that are marked as (positively or negatively) monotone.
    pub fn monotone_arguments(&self) -> &BTreeMap<usize, Monotonicity> {
        &self.monotone_arguments
    }

    /// Return the declared monotonicity of argument `i`, if any.
    pub fn monotonicity(&self, i: usize) -> Option<Monotonicity> {
        self.monotone_arguments.get(&i).copied()
    }

    /// Mark argument `arg_index` as positively or negatively monotone.
    ///
    /// Repeating the same polarity is a no-op. Changing an already marked polarity is an error;
    /// conflicting polarities on the same argument can still be expressed as two separate
    /// [`FunctionMonotonicity`] values.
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

    /// If the given spec uses the same name, ensure that the arity and types of all
    /// symbols are compatible.
    ///
    /// TODO: We might want to turn this off in release mode if it turns out to affect performance?
    pub fn check_compatibility(&self, other: &FunctionMonotonicity) {
        check_same_name_compatible(&self.name, &self.symbol, &other.name, &other.symbol);
    }
}

impl PartialEq for FunctionMonotonicity {
    fn eq(&self, other: &Self) -> bool {
        self.check_compatibility(other);
        self.name.eq(&other.name) && self.monotone_arguments.eq(&other.monotone_arguments)
    }
}

impl Eq for FunctionMonotonicity {}

impl Hash for FunctionMonotonicity {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write(self.name.as_bytes());
        self.monotone_arguments.hash(state);
    }
}

impl PartialOrd for FunctionMonotonicity {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for FunctionMonotonicity {
    fn cmp(&self, other: &Self) -> Ordering {
        self.check_compatibility(other);
        self.name
            .cmp(&other.name)
            .then(self.monotone_arguments.cmp(&other.monotone_arguments))
    }
}

fn check_function_sorts(symbol: &FuncDecl) -> anyhow::Result<()> {
    check_is_supported_scalar(symbol.range())?;
    for i in 0..symbol.arity() {
        let domain = symbol
            .domain(i)
            .expect("Correctness violation: Argument must exist");
        check_is_supported_scalar(domain)?;
    }
    Ok(())
}

fn check_same_name_compatible(name: &str, symbol: &FuncDecl, other_name: &str, other: &FuncDecl) {
    if name == other_name {
        let arity = symbol.arity();
        assert_eq!(arity, other.arity());
        assert_eq!(symbol.range(), other.range());
        for i in 0..arity {
            assert_eq!(symbol.domain(i), other.domain(i));
        }
    }
}
