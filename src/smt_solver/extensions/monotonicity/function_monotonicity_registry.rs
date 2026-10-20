use crate::smt_solver::extensions::FunctionName;
use crate::smt_solver::extensions::monotonicity::{FunctionMonotonicity, MonotonicityConstraint};
use anyhow::bail;
use std::collections::BTreeMap;

/// Lightweight registry that collects and manages monotonicity registrations
/// for uninterpreted functions and can be used by any monotonicity solver extension.
/// The registry can be frozen to prevent further registrations.
///
/// Note: This is (for now) only intended for uninterpreted functions; fully specified update
/// functions should be checked separately.
#[derive(Debug, Default)]
pub struct FunctionMonotonicityRegistry {
    function_data: BTreeMap<FunctionName, FunctionMonotonicity>,
    frozen: bool,
}

impl FunctionMonotonicityRegistry {
    /// Register monotonicity of one function argument.
    ///
    /// # Errors
    ///
    /// Fails after the registry has been frozen, or if the registration conflicts with an
    /// existing monotonicity marking for the same argument.
    pub fn register(&mut self, constraint: MonotonicityConstraint) -> anyhow::Result<()> {
        if self.frozen {
            bail!("Monotonicity constraint has already been applied; Can't register new ones");
        }

        let name = constraint.name().to_string();
        let arg_index = constraint.arg_index();
        let monotonicity = constraint.monotonicity();
        if !self.function_data.contains_key(&name) {
            self.function_data.insert(
                name.clone(),
                FunctionMonotonicity::new_unmarked(constraint.into_symbol())?,
            );
        }
        self.function_data
            .get_mut(&name)
            .expect("monotonicity spec must exist after insert")
            .set_monotonicity(arg_index, monotonicity)
    }

    /// Prevent further registrations.
    ///
    /// Returns `true` the first time this is called, `false` if the registry is already frozen.
    /// Monotonicity specifications remain available via [`Self::function_data`].
    pub fn freeze(&mut self) -> bool {
        if self.frozen {
            false
        } else {
            self.frozen = true;
            true
        }
    }

    /// Iterate over accumulated function monotonicity data.
    pub fn function_data(&self) -> impl Iterator<Item = &FunctionMonotonicity> {
        self.function_data.values()
    }

    pub fn contains(&self, name: &str) -> bool {
        self.function_data.contains_key(name)
    }

    /// Return the monotonicity specification registered for the named function, if any.
    pub fn function_monotonicity(&self, name: &str) -> Option<&FunctionMonotonicity> {
        self.function_data.get(name)
    }
}
