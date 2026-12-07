use crate::bn_inference::constraints::{check_space_exists, check_variable_exists, space_bounds};
use crate::bn_inference::{Encoder, InferenceConstraint, InferenceProblem, ProblemEncoder};
use crate::smt_solver::{FnSpec, FunctionDataRegistry, Solver};
use biodivine_lib_param_bn::VariableId;
use log::info;
use z3::ast::Bool;

/// Requires the update function of a variable to give a particular output on every input in a
/// space (projected to its regulators), e.g. "`f_v(1, *, *) = 0`".
///
/// It is read from `` equal : `$<variable>/#<space>` : <0|1> : `` (or `not_equal`). **Boolean**
/// models only and always hard.
///
/// This constraint is encoded as one [`FnSpec`], handled similarly to the specifications
/// derived from `SpaceIsTrapSpace` constraints. Values of the space that nothing fixes are
/// chosen by the solver, so binding every regulator states a single fixed cube.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct UpdateFunctionOnSpace {
    space: String,
    variable: VariableId,
    output: bool,
}

impl UpdateFunctionOnSpace {
    pub fn new(space: &str, variable: VariableId, output: bool) -> Self {
        UpdateFunctionOnSpace {
            space: space.to_string(),
            variable,
            output,
        }
    }

    /// The name of the space.
    pub fn space(&self) -> &str {
        &self.space
    }

    /// The variable whose update function is specified.
    pub fn variable(&self) -> VariableId {
        self.variable
    }

    /// The required output.
    pub fn output(&self) -> bool {
        self.output
    }

    /// Inputs in the space (projected to the regulators, in argument order) give the required
    /// output.
    fn mk_specification(&self, encoder: &dyn Encoder) -> FnSpec {
        let args = encoder.problem()[self.variable]
            .regulators_iter()
            .map(|regulator| space_bounds(encoder, &self.space, regulator))
            .collect();
        let output = Bool::from_bool(self.output);
        FnSpec::new(args, (output.clone(), output))
    }

    /// Add the specification encoded using `encoder` to `function_data`.
    /// See [`ProblemEncoder::register_specification`].
    pub(crate) fn register_specification(
        &self,
        wild_type: &ProblemEncoder,
        encoder: &dyn Encoder,
        function_data: &mut FunctionDataRegistry,
    ) -> Result<(), anyhow::Error> {
        let spec = self.mk_specification(encoder);
        wild_type.register_specification(encoder, self.variable, spec, function_data)
    }
}

impl InferenceConstraint for UpdateFunctionOnSpace {
    /// Checks that the space and the variable exist.
    fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        check_space_exists(problem, &self.space)?;
        check_variable_exists(problem, self.variable)?;
        Ok(())
    }

    /// If this constraint is (at least partially) encoded into a formula using `encoder`, assert
    /// it.
    /// The specification part itself is registered with `register_specification`.
    fn assert_self(&self, encoder: &dyn Encoder, solver: &mut Solver) -> Result<(), anyhow::Error> {
        let spec = self.mk_specification(encoder);
        if let Some(formula) = encoder
            .encode_update_function_spec(self.variable, spec)
            .formula
        {
            info!(
                "Asserting: the update of `{}` is {} on space `{}` (as a formula without function symbols).",
                encoder.problem()[self.variable].name,
                u8::from(self.output),
                self.space
            );
            solver.assert(&formula)?;
        }
        Ok(())
    }
}
