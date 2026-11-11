use crate::bn_inference::SimpleInferenceConstraint;
use crate::bn_inference::constraints::ConstraintStrings;
use crate::bn_inference::{Encoder, InferenceConstraint, InferenceProblem};
use crate::smt_solver::Solver;
use anyhow::{Error, bail};
use biodivine_lib_param_bn::ModelAnnotation;
use log::info;
use num_rational::BigRational;
use num_traits::{One, Signed};
use std::fmt::{Debug, Formatter};

/// A wrapper for [`SimpleInferenceConstraint`] allowing to designate a constraint as "soft".
/// Soft constraints do not have to be satisfied, but violation incurs a penalty that the solver
/// will attempt to minimize.
///
/// Weights parsed from annotations must be positive (see [`SoftConstraint::wrap_if_soft`]).
///
/// Soft constraints can optionally belong to numbered priority classes, in which case the solver
/// will treat these as independent optimization criteria subject to ascending priority.
/// Ordering class `0` is the default (maximal) optimization priority.
///
/// *Note that you can also create dedicated soft constraints directly by implementing
/// [`InferenceConstraint`]. However, [`SoftConstraint`] makes it possible to interpret instances
/// of [`SimpleInferenceConstraint`] as soft constraints directly without any code duplication.*
pub struct SoftConstraint {
    pub constraint: Box<dyn SimpleInferenceConstraint>,
    pub priority_class: u32,
    pub weight: BigRational,
}

impl SoftConstraint {
    pub fn with_weight<C: SimpleInferenceConstraint>(constraint: C, weight: BigRational) -> Self {
        SoftConstraint {
            constraint: Box::new(constraint),
            priority_class: 0,
            weight,
        }
    }

    pub fn with_weight_and_class<C: SimpleInferenceConstraint>(
        constraint: C,
        weight: BigRational,
        priority_class: u32,
    ) -> Self {
        SoftConstraint {
            constraint: Box::new(constraint),
            priority_class,
            weight,
        }
    }

    /// Read the soft metadata `(priority_class, weight)` of the provided model annotation, or
    /// `None` if it has neither a `weight` nor a `priority_class` key. A missing class is `0`, and
    /// a missing weight is `1`.
    ///
    /// Fails if the weight is not positive: Z3 cannot handle negative weights, and zero weights
    /// would break the guarantees of soft constraint enumeration (e.g., the maximal sets of
    /// satisfied soft constraints).
    ///
    /// Also fails if `weight` or `priority_class` is followed by more keys on its line (e.g.,
    /// `weight : 10 : priority_class : 7`): only the last key of a line gets a value, so such a
    /// constraint would otherwise silently become hard. Each key goes on its own line.
    pub fn read_metadata(metadata: &ModelAnnotation) -> Result<Option<(u32, BigRational)>, Error> {
        for key in [ConstraintStrings::PRIORITY_CLASS, ConstraintStrings::WEIGHT] {
            if let Some(node) = metadata.get_child(&[key])
                && !node.children().is_empty()
            {
                bail!(
                    "Malformed `{key}`: it must end its line; write `weight` and `priority_class` on separate lines."
                );
            }
        }
        let mut priority_class: Option<u32> = None;
        if let Some(class) = metadata.get_value(&[ConstraintStrings::PRIORITY_CLASS]) {
            priority_class = Some(class.parse::<u32>()?);
        };
        let mut weight: Option<BigRational> = None;
        if let Some(weight_str) = metadata.get_value(&[ConstraintStrings::WEIGHT]) {
            let value = big_rational_str::str_to_big_rational(weight_str)?;
            if !value.is_positive() {
                bail!("Soft constraint weight must be positive (got `{weight_str}`).");
            }
            weight = Some(value);
        };
        if priority_class.is_none() && weight.is_none() {
            return Ok(None);
        };
        Ok(Some((
            priority_class.unwrap_or(0u32),
            weight.unwrap_or(BigRational::one()),
        )))
    }

    /// Wraps a given constraint into a soft constraint if the provided model annotation has soft
    /// metadata (see [`SoftConstraint::read_metadata`]); otherwise, it remains a hard constraint.
    pub fn wrap_if_soft<INNER: SimpleInferenceConstraint + InferenceConstraint + 'static>(
        inner: INNER,
        metadata: &ModelAnnotation,
    ) -> Result<Box<dyn InferenceConstraint>, Error> {
        Ok(match Self::read_metadata(metadata)? {
            Some((priority_class, weight)) => {
                Box::new(Self::with_weight_and_class(inner, weight, priority_class))
            }
            None => Box::new(inner),
        })
    }
}

impl InferenceConstraint for SoftConstraint {
    fn validate(&self, problem: &InferenceProblem) -> Result<(), Error> {
        self.constraint.validate(problem)
    }

    fn assert_self(&self, encoder: &dyn Encoder, solver: &mut Solver) -> Result<(), Error> {
        let assertion = self.constraint.mk_assertion(encoder)?;
        info!(
            "Asserting soft constraint `{:?}` with `weight={}` and `priority_class={:?}`",
            self.constraint, self.weight, self.priority_class
        );
        solver.assert_soft(&assertion, self.priority_class, &self.weight)?;
        Ok(())
    }

    fn soft_priority_class(&self) -> Option<u32> {
        Some(self.priority_class)
    }
}

impl Debug for SoftConstraint {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "SoftConstraint {{ constraint: {:?}, weight: {}, priority_class: {} }}",
            self.constraint, self.weight, self.priority_class
        )
    }
}

#[cfg(test)]
mod tests {
    use super::SoftConstraint;
    use biodivine_lib_param_bn::ModelAnnotation;
    use num_rational::BigRational;

    #[test]
    fn read_metadata_needs_one_key_per_line() {
        let read =
            |lines: &str| SoftConstraint::read_metadata(&ModelAnnotation::from_model_string(lines));

        let separate = read("#! weight : 10\n#! priority_class : 7\n").unwrap();
        assert_eq!(separate, Some((7, BigRational::from_integer(10.into()))));

        // On one line, only `priority_class` (resp. `weight`) gets a value, nested under the other
        // key, so the metadata would silently be lost.
        for line in [
            "#! weight : 10 : priority_class : 7\n",
            "#! priority_class : 7 : weight : 10\n",
        ] {
            let error = read(line).unwrap_err();
            assert!(error.to_string().contains("separate lines"), "{error}");
        }
    }
}
