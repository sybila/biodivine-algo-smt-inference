use super::WildTypeEncoder;
use crate::bn_inference::{Encoder, InferenceProblem, UpdateFunctionDefinition};
use crate::smt_solver::utils::TypedAst;
use anyhow::bail;
use biodivine_lib_param_bn::VariableId;
use std::collections::BTreeMap;

/// A wrapper around [`WildTypeEncoder`] that overrides the update functions of certain variables
/// with constants, implementing a permanent perturbation (over-expression or knockout).
///
/// Each constant must fall within the domain of its variable. Symbolic states are shared with
/// the wild-type encoder, so the perturbation only changes calls to an update function.
/// Regulation perturbations are not supported.
pub struct PerturbationEncoder<'a> {
    wild_type: &'a WildTypeEncoder,
    perturbation: BTreeMap<VariableId, u32>,
}

impl<'a> PerturbationEncoder<'a> {
    pub fn new(
        encoder: &'a WildTypeEncoder,
        perturbation: BTreeMap<VariableId, u32>,
    ) -> Result<Self, anyhow::Error> {
        for (var, val) in &perturbation {
            let (min, max) = encoder.problem[*var].domain;
            if *val < min || *val > max {
                bail!(
                    "Invalid perturbation: Perturbed `{var:?}` value `{val}` is out of bounds (`[{min},{max}]`)"
                );
            }
        }
        Ok(Self {
            wild_type: encoder,
            perturbation,
        })
    }
}

impl Encoder for PerturbationEncoder<'_> {
    fn problem(&self) -> &InferenceProblem {
        &self.wild_type.problem
    }

    fn state_atom(&self, state: &str, variable: VariableId) -> &TypedAst {
        self.wild_type.state_atom(state, variable)
    }

    fn update_function(&self, _variable: VariableId) -> &UpdateFunctionDefinition {
        // Only properties that read the function declaration call this. Those properties are
        // not declared under a perturbation.
        unimplemented!("PerturbationEncoder::update_function semantics is not finalized.")
    }

    fn mk_update_function_call(&self, variable: VariableId, args: &[TypedAst]) -> TypedAst {
        if let Some(level) = self.perturbation.get(&variable) {
            self.problem()[variable].ast_type().new_value(*level)
        } else {
            self.wild_type.mk_update_function_call(variable, args)
        }
    }
}
