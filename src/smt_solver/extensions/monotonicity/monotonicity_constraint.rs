use crate::smt_solver::utils::check_is_supported_scalar;
use anyhow::bail;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use z3::FuncDecl;

/// Prescribes that a specific uninterpreted function must be either positively or negatively
/// monotone in one of its arguments.
///
/// Two functions are considered equal when they have the same name; incompatible declarations
/// (same name, but different domain/range produce panics). Furthermore, the function domain and
/// range types must be supported (currently `Bool` and `Int` are supported).
///
/// TODO:
///   Maybe we should extract `(symbol, name)` to some "typed declaration" type, because this
///   pattern will probably appear somewhere else in the code too. If we ever do that, we could
///   probably get rid of (or rather refactor) some of the existing helper functions, such as
///   `extract_function_type_signature`, because that "typed declaration" would have guaranteed
///   known domain and range types.
#[derive(Debug)]
pub struct MonotonicityConstraint {
    symbol: FuncDecl,
    name: String, // Internal copy of the name so that we don't need to copy it for every check.
    arg_index: usize,
    is_positive: bool,
}

impl MonotonicityConstraint {
    /// Create a new monotonicity constraint.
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

        check_is_supported_scalar(symbol.range())?;
        for i in 0..arity {
            let domain = symbol
                .domain(i)
                .expect("Correctness violation: Argument must exist");
            check_is_supported_scalar(domain)?;
        }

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

    /// If the given constraint uses the same name, ensure that the arity and types of all
    /// symbols are compatible.
    ///
    /// TODO: We might want to turn this off in release mode if it turns out to affect performance?
    pub fn check_compatibility(&self, other: &MonotonicityConstraint) {
        if self.name == other.name {
            let arity = self.symbol.arity();
            assert_eq!(arity, other.symbol.arity());
            assert_eq!(self.symbol.range(), other.symbol.range());
            for i in 0..arity {
                assert_eq!(self.symbol.domain(i), other.symbol.domain(i));
            }
        }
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
