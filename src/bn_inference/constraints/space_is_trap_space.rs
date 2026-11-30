use crate::bn_inference::constraints::{ConstraintStrings, check_space_exists, sorted_map};
use crate::bn_inference::{Encoder, InferenceConstraint, InferenceProblem, ProblemEncoder};
use crate::smt_solver::{FnSpec, FunctionDataRegistry, Solver};
use biodivine_lib_param_bn::{ModelAnnotation, VariableId};
use log::info;
use z3::ast::Bool;

/// Requires a space to be a trap space: every update function maps the space (projected to its
/// regulators) into the space (at its variable). **Boolean** models only and always hard. Like
/// every space, it is never empty (`ProblemEncoder` asserts `low <= high`; an optional trap space
/// would need a selector).
///
/// Each `f_v` gets the specification "inputs in the space give an output in the space"
/// ([`FnSpec`]), and the encoder decides how it applies ([`Encoder::encode_update_function_spec`]):
/// - uninterpreted `f_v`: a specification, for a trap-space extension (`register_specifications`);
/// - fully specified `f_v`, or a `must` output perturbation of `v`: a formula, asserted directly
///   (`assert_self`);
/// - candidate output perturbation of `v`: additionally a formula for the replacement value, and
///   the output interval of the specification becomes trivial when the perturbation is selected.
///
/// Under a perturbation, the interval of each perturbed regulator in the specification is
/// replaced by its value, `[value, value]`. For a candidate perturbation with selector `s`, each
/// bound `b` becomes `ite(s, value, b)`: the value if selected, the original interval otherwise.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SpaceIsTrapSpace {
    space: String,
}

impl SpaceIsTrapSpace {
    pub fn new(space: &str) -> Self {
        SpaceIsTrapSpace {
            space: space.to_string(),
        }
    }

    pub fn space(&self) -> &str {
        &self.space
    }

    /// Read the trap-space requirements `space : trap_space : <name> :`, one per line. A trap
    /// space is always hard for now, so any annotation nested under the name (e.g., `weight`)
    /// is rejected.
    pub fn read_from(annotation: &ModelAnnotation) -> Result<Vec<Self>, anyhow::Error> {
        let path = [ConstraintStrings::SPACE, ConstraintStrings::TRAP_SPACE];
        let Some(root) = annotation.get_child(&path) else {
            return Ok(Vec::new());
        };
        if let Some(value) = root.value() {
            anyhow::bail!(
                "Unexpected value `{value}` in `space : trap_space`; expected `space : trap_space : <name> :`"
            );
        }

        let mut result = Vec::new();
        for (space, node) in sorted_map(root.children()) {
            if let Some(key) = sorted_map(node.children()).into_keys().next() {
                anyhow::bail!("Unexpected `{key}` in `space : trap_space : {space}`.");
            }
            if let Some(value) = node.value().filter(|it| !it.trim().is_empty()) {
                anyhow::bail!(
                    "Unexpected value `{value}` in `space : trap_space : {space}`; expected `space : trap_space : {space} :`"
                );
            }
            result.push(Self::new(space));
        }
        Ok(result)
    }

    /// The `(low, high)` bounds of `variable` in the space.
    fn bounds(&self, encoder: &dyn Encoder, variable: VariableId) -> (Bool, Bool) {
        let space = encoder
            .problem()
            .get_space(&self.space)
            .expect("Correctness violation: Space does not exist.");
        let bound = |state: &str| {
            encoder
                .state_atom(state, variable)
                .as_bool()
                .expect("Correctness violation: Space atoms must be `Bool`.")
                .clone()
        };
        (bound(space.low()), bound(space.high()))
    }

    /// The subspace specification of the update function of `variable` given by the space:
    /// inputs in the space (projected to its regulators, in argument order) give an output in
    /// the space.
    fn mk_specification(&self, encoder: &dyn Encoder, variable: VariableId) -> FnSpec {
        let args = encoder.problem()[variable]
            .regulators_iter()
            .map(|regulator| self.bounds(encoder, regulator))
            .collect();
        FnSpec::new(args, self.bounds(encoder, variable))
    }

    /// Add the specification of every uninterpreted update function to `function_data`. Called
    /// from [`ProblemEncoder::prepare`], after all monotone arguments are registered.
    ///
    /// - `wild_type` gives the function declarations, which a perturbation never changes.
    /// - `encoder` (the constraint's: `wild_type` itself, or its perturbation encoder) decides
    ///   how each specification applies ([`Encoder::encode_update_function_spec`]). Only those
    ///   that stay specifications are added; the ones directly encoded as formulas are asserted
    ///   in [`InferenceConstraint::assert_self`].
    pub(crate) fn register_specifications(
        &self,
        wild_type: &ProblemEncoder,
        encoder: &dyn Encoder,
        function_data: &mut FunctionDataRegistry,
    ) -> Result<(), anyhow::Error> {
        for variable in wild_type.problem.variables() {
            let Some(declaration) = wild_type.update_function(variable).as_uninterpreted() else {
                continue;
            };

            let spec = self.mk_specification(encoder, variable);
            // Only add the specification if it stays a specification (i.e., is not simplified to
            // a formula).
            if let Some(spec) = encoder
                .encode_update_function_spec(variable, spec)
                .specification
            {
                function_data
                    .get_mut(&declaration.name())
                    .expect("Correctness violation: Uninterpreted function must be declared.")
                    .add_specification(spec)?;
            }
        }
        Ok(())
    }
}

impl InferenceConstraint for SpaceIsTrapSpace {
    /// Checks that the space is declared in the problem.
    fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        check_space_exists(problem, &self.space)?;
        Ok(())
    }

    /// Only assert the formula part of each encoded specification
    /// (`UpdateFunctionSpec::formula`), if it has one. That includes:
    /// - the whole condition of a fully specified function, or of a `must` output perturbation;
    /// - the replacement-value part of a candidate output perturbation.
    ///
    /// The processed specification part (of uninterpreted update functions) **gets nothing here**:
    /// a trap-space extension enforces it later.
    fn assert_self(&self, encoder: &dyn Encoder, solver: &mut Solver) -> Result<(), anyhow::Error> {
        info!(
            "Asserting: space `{}` is a trap space (the specifications of uninterpreted functions are enforced by a trap-space extension).",
            self.space
        );

        let mut conjuncts = Vec::new();
        for variable in encoder.problem().variables() {
            let spec = self.mk_specification(encoder, variable);
            if let Some(formula) = encoder.encode_update_function_spec(variable, spec).formula {
                info!(
                    "Asserting: the update of `{}` is trapped in space `{}` (as a formula without function symbols).",
                    encoder.problem()[variable].name,
                    self.space
                );
                conjuncts.push(formula);
            }
        }

        if !conjuncts.is_empty() {
            solver.assert(&Bool::and(&conjuncts))?;
        }
        Ok(())
    }
}
