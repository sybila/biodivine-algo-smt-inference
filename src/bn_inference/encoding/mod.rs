use crate::bn_inference::InferenceProblem;
use crate::bn_inference::UpdateFunctionDefinition;
use crate::smt_solver::utils::TypedAst;
use biodivine_lib_param_bn::VariableId;
use std::collections::BTreeMap;

mod decode;
mod encode;

/// A static collection of SMT formulas and declarations that are collectively used to
/// actually encode an [`InferenceProblem`] into a solver query. Subsequently, this object
/// is also used to translate the elements of the resulting model back into an interpretable
/// result.
pub struct InferenceProblemEncoder {
    /// Referencing the associated inference problem.
    pub problem: InferenceProblem,
    /// Update function definitions of model variables.
    update_functions: BTreeMap<VariableId, UpdateFunctionDefinition>,
    /// Assigns each declared state the literals necessary to construct the state.
    state_atoms: BTreeMap<String, BTreeMap<VariableId, TypedAst>>,
}
