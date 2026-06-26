use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::constraints::{check_space_exists, check_state_exists};
use crate::bn_inference::{InferenceConstraint, InferenceProblem, InferenceProblemEncoder};
use crate::smt_solver::AbstractMonotoneSolver;
use crate::smt_solver::typed_ast::MapDynAst;
use anyhow::Error;
use log::info;
use z3::ast::{Bool, forall_const};

/// Constraint which enforces that a given space is a trap space, i.e. that the
/// update function of every variable maps all input vectors within the space to
/// an output within the space.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SpaceIsTrapSpace {
    space: String,
}

impl SpaceIsTrapSpace {
    pub fn new(space: &str) -> Self {
        Self {
            space: space.to_string(),
        }
    }
}

impl<SOLVER: AbstractMonotoneSolver + 'static> InferenceConstraint<SOLVER> for SpaceIsTrapSpace {
    fn validate(&self, problem: &InferenceProblem<SOLVER>) -> Result<(), Error> {
        let space = problem
            .get_space(&self.space)
            .ok_or_else(|| anyhow::anyhow!("Space `{}` not found.", self.space))?;
        check_space_exists(problem, space.name())?;
        check_state_exists(problem, space.low())?;
        check_state_exists(problem, space.high())?;
        Ok(())
    }

    fn assert_self(
        &self,
        encoder: &InferenceProblemEncoder<SOLVER>,
        solver: &mut SOLVER,
    ) -> Result<(), Error> {
        info!("Asserting: space `{}` is a trap space.", self.space);

        let space = encoder
            .problem
            .get_space(&self.space)
            .ok_or_else(|| anyhow::anyhow!("Space `{}` not found.", self.space))?;

        for var in encoder.problem.variables() {
            // Output bounds for the update function of the given variable.
            let output_low = encoder.state_atom(space.low(), var).clone();
            let output_high = encoder.state_atom(space.high(), var).clone();

            // Input bounds specifying the projected space on the regulators of the given variable.
            let argument_low = encoder.problem[var]
                .regulators_iter()
                .map(|regulator| encoder.state_atom(space.low(), regulator).clone())
                .collect::<Vec<_>>();
            let argument_high = encoder.problem[var]
                .regulators_iter()
                .map(|regulator| encoder.state_atom(space.high(), regulator).clone())
                .collect::<Vec<_>>();

            match encoder.update_function(var) {
                // For uninterpreted update functions, just declare the space specification.
                UpdateFunctionDefinition::Uninterpreted(function) => {
                    solver.set_space_specification(
                        function,
                        &argument_low,
                        &argument_high,
                        &output_low,
                        &output_high,
                    )?;
                }
                // For fully specified update functions, assert the space specification directly.
                // This is similar to how monotonicity constraints are handled.
                UpdateFunctionDefinition::FullySpecified(_) => {
                    let quantified_args = encoder.problem[var]
                        .regulators_iter()
                        .map(|regulator| {
                            encoder.problem[regulator]
                                .ast_type()
                                .new_fresh_const("trap_space")
                        })
                        .collect::<Vec<_>>();

                    let input_in_bounds = quantified_args
                        .iter()
                        .enumerate()
                        .map(|(i, arg)| {
                            Ok(Bool::and(&[
                                argument_low[i].le(arg)?,
                                arg.le(&argument_high[i])?,
                            ]))
                        })
                        .collect::<Result<Vec<_>, anyhow::Error>>()?;

                    let f_output = encoder.mk_update_function_call(var, &quantified_args);
                    let output_in_bounds =
                        Bool::and(&[output_low.le(&f_output)?, f_output.le(&output_high)?]);

                    solver.assert(&forall_const(
                        &quantified_args.iter().dyn_vec(),
                        &[],
                        &Bool::and(&input_in_bounds).implies(&output_in_bounds),
                    ));
                }
            }
        }

        Ok(())
    }
}
