use crate::bn_inference::{Encoder, InferenceProblem};
use crate::smt_solver::Solver;
use downcast_rs::{Downcast, impl_downcast};
use std::fmt::Debug;
use z3::ast::Bool;

/// Implemented by objects that can be used to assert constraints in an [`InferenceProblem`].
///
/// The assertion method has access to an [`Encoder`], which maps the elements of the inference
/// problem to SMT formulas and provides access to the underlying [`InferenceProblem`].
pub trait InferenceConstraint: Downcast + Debug {
    /// Validate that this constraint can be safely asserted in the given inference problem.
    fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error>;

    /// Assert this constraint into the given [`Solver`], relying on data from the given
    /// [`InferenceProblem`] and [`Encoder`].
    fn assert_self(&self, encoder: &dyn Encoder, solver: &mut Solver) -> Result<(), anyhow::Error>;

    /// The priority class of the soft assertions this constraint can make (`None` if it only
    /// makes hard assertions).
    ///
    // TODO: This is sort of a workaround since not all types of "soft" constraints fit into the
    //       SoftConstraint framework, but we still need an easy way to check for potential
    //       priority classes (without downcasting to the concrete constraint type). For example,
    //       this can be used for CEGAR properties like AllFixedPoints. In the future (once there
    //       are more such special cases), we may refactor the constraint system to be more
    //       flexible.
    fn soft_priority_class(&self) -> Option<u32> {
        None
    }
}

impl_downcast!(InferenceConstraint);

/// A boxed, dynamic variant of [`InferenceConstraint`].
pub type DynInferenceConstraint = Box<dyn InferenceConstraint>;

/// A simplified variant of [`InferenceConstraint`] that is used in situations where
/// the whole constraint can be expressed as a single formula, without requiring addition
/// interaction with the solver or other special treatment.
///
/// Simple constraints can either implement [`InferenceConstraint`] via
/// `impl_simple_as_inference_constraint`, or they can be wrapped into
/// `crate::bn_inference::constraints::SoftConstraint` to allow optimization as
/// soft constraints.
pub trait SimpleInferenceConstraint: Downcast + Debug {
    /// Equivalent to [`InferenceConstraint::validate`].
    fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error>;

    /// Produce a formula that can be given to the solver when
    /// [`InferenceConstraint::assert_self`] is called.
    fn mk_assertion(&self, encoder: &dyn Encoder) -> Result<Bool, anyhow::Error>;
}

impl_downcast!(SimpleInferenceConstraint);

/// TODO: Stand-in for `#[derive(InferenceConstraint)]` that targets this module.
///
/// TODO: Do not replace this with a blanket `impl<T: SimpleInferenceConstraint> InferenceConstraint
/// for T` (conflicts with the explicit impls on `SoftConstraint` / essential / monotone).
/// The crate derive stays pointed at deprecated.
macro_rules! impl_simple_as_inference_constraint {
    ($name:ty) => {
        impl crate::bn_inference::InferenceConstraint for $name {
            fn validate(
                &self,
                problem: &crate::bn_inference::InferenceProblem,
            ) -> Result<(), anyhow::Error> {
                crate::bn_inference::SimpleInferenceConstraint::validate(self, problem)
            }

            fn assert_self(
                &self,
                encoder: &dyn crate::bn_inference::Encoder,
                solver: &mut crate::smt_solver::Solver,
            ) -> Result<(), anyhow::Error> {
                log::info!("Asserting: `{self:?}`.");
                let assertion =
                    crate::bn_inference::SimpleInferenceConstraint::mk_assertion(self, encoder)?;
                solver.assert(&assertion)?;
                Ok(())
            }
        }
    };
}
pub(crate) use impl_simple_as_inference_constraint;
