mod inference_problem;
pub use inference_problem::InferenceProblem;

mod perturbation;
pub use perturbation::{PerturbationEntry, PerturbationMode, PerturbationValue, PerturbedElement};

mod space;
pub use space::{Space, SpaceValue};

mod legacy_annotations;

pub(crate) mod encoding;
pub use encoding::DEFAULT_MAX_SPEC_EXPANSION_ARITY;
pub use encoding::Encoder;
pub use encoding::FreshStatesEncoder;
pub use encoding::PerturbationEncoder;
pub use encoding::ProblemEncoder;
pub use encoding::UpdateFunctionSpec;

mod inference_constraint;
pub use inference_constraint::DynInferenceConstraint;
pub use inference_constraint::InferenceConstraint;
pub use inference_constraint::SimpleInferenceConstraint;
pub(crate) use inference_constraint::impl_simple_as_inference_constraint;

mod update_function_definition;
pub use update_function_definition::UpdateFunctionDefinition;

pub mod constraints;

mod enumeration;
pub use enumeration::{BlockingAtom, EnumerationOptions};

mod extremal_trap_spaces;
pub use extremal_trap_spaces::{
    ExtremalTrapSpacesOptions, MaximalTrapSpacesOptions, MinimalTrapSpacesOptions,
    TrapSpaceExtremum, enumerate_extremal_trap_spaces, enumerate_maximal_trap_spaces,
    enumerate_minimal_trap_spaces, for_each_extremal_trap_space, for_each_maximal_trap_space,
    for_each_minimal_trap_space,
};

#[cfg(test)]
mod integration_tests;
