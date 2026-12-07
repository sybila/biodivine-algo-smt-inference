use crate::bn_inference::constraints::{
    CmpOp, ComparedValue, ConstraintStrings, SoftConstraint, StateIsFixedPoint, ValueComparison,
    check_variable_domain, check_variable_exists, sorted_map,
};
use crate::bn_inference::{
    Encoder, FreshStatesEncoder, InferenceConstraint, InferenceProblem, SimpleInferenceConstraint,
};
use crate::smt_solver::Solver;
use crate::smt_solver::extensions::all_fixed_points_cegar::{
    AllFixedPointsCegarExtension, AllFixedPointsProperty,
};
use anyhow::{Error, anyhow, bail};
use biodivine_lib_param_bn::{BooleanNetwork, ModelAnnotation};
use log::info;
use num_rational::BigRational;
use z3::ast::Bool;

/// Every fixed point that satisfies all `when` comparisons must satisfy all `then` comparisons
/// (under a perturbation, the fixed points of the perturbed network). Enforced by CEGAR: see
/// [`AllFixedPointsCegarExtension`], built by `ProblemEncoder::prepare`.
///
/// Operands are constants, `X`, or `$X` (read as `X`, which equals it at a fixed point). The
/// comparisons are stored over the undeclared state [`AFP_COUNTEREXAMPLE_STATE`].
///
/// A soft property costs `weight` in `priority_class` for every violating fixed point.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct AllFixedPoints {
    name: String,
    when: Vec<ValueComparison>,
    then: Vec<ValueComparison>,
    /// `(priority_class, weight)` of a soft property; `None` if it is hard.
    soft: Option<(u32, BigRational)>,
}

/// The fresh state that the comparisons of an [`AllFixedPoints`] refer to (the counterexample).
pub const AFP_COUNTEREXAMPLE_STATE: &str = "__afp_counterexample";

/// Parse an operand: a constant, `X`, or `$X` (read as `X`: reading the value instead of calling
/// the update also avoids the stricter typing of update outputs, which rejects a multivalued `$X`
/// compared to `0` or `1`). A state (`state/X`) is not allowed, because the state is the
/// quantified fixed point.
fn read_operand(key: &str, psbn: &BooleanNetwork) -> Result<ComparedValue, Error> {
    if let Ok(constant) = key.parse::<u32>() {
        return Ok(ComparedValue::Constant(constant));
    }
    if key.contains('/') {
        bail!("Expected a constant, `X`, or `$X` (no state) in `all_fixed_points`, got `{key}`.");
    }
    let name = key.strip_prefix('$').unwrap_or(key);
    let variable = psbn
        .as_graph()
        .find_variable(name)
        .ok_or_else(|| anyhow!("Variable not found: `{name}`"))?;
    Ok(ComparedValue::VariableInState(
        AFP_COUNTEREXAMPLE_STATE.to_string(),
        variable,
    ))
}

/// Check that the variables of `comparison` exist and that a constant compared to a variable is
/// in its domain. (`ValueComparison::validate` would also require the state to exist.)
fn validate_comparison(
    comparison: &ValueComparison,
    problem: &InferenceProblem,
) -> Result<(), Error> {
    let operands = [&comparison.left, &comparison.right];
    for operand in operands {
        if let Some(var) = operand.as_variable() {
            check_variable_exists(problem, var)?;
        }
    }
    for (a, b) in [(operands[0], operands[1]), (operands[1], operands[0])] {
        if let (Some(var), Some(value)) = (a.as_variable(), b.as_constant()) {
            check_variable_domain(problem, var, value)?;
        }
    }
    Ok(())
}

impl AllFixedPoints {
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The `when` comparisons, over [`AFP_COUNTEREXAMPLE_STATE`].
    pub fn when(&self) -> &[ValueComparison] {
        &self.when
    }

    /// The `then` comparisons, over [`AFP_COUNTEREXAMPLE_STATE`].
    pub fn then(&self) -> &[ValueComparison] {
        &self.then
    }

    /// `(priority_class, weight)` of a soft property; `None` if it is hard.
    pub fn soft(&self) -> Option<&(u32, BigRational)> {
        self.soft.as_ref()
    }

    /// Read all `all_fixed_points` properties from `annotation` (the root, or a
    /// `perturbed : <name>` node).
    ///
    /// With `with_weights`, the property-level `weight` / `priority_class` make the property soft
    /// (see [`SoftConstraint::read_metadata`]), and metadata on `then` comparisons is rejected;
    /// otherwise, all soft metadata is ignored, like for the other constraints read without
    /// weights. Metadata under `when` is always rejected (`when` is the hard context).
    pub fn read_from(
        psbn: &BooleanNetwork,
        annotation: &ModelAnnotation,
        with_weights: bool,
    ) -> Result<Vec<Self>, Error> {
        let mut result = Vec::new();
        let Some(properties) = annotation.get_child(&[ConstraintStrings::ALL_FIXED_POINTS]) else {
            return Ok(result);
        };
        for (name, node) in sorted_map(properties.children()) {
            reject_value(node, &format!("all_fixed_points : {name}"))?;
            for key in sorted_map(node.children()).into_keys() {
                match key.as_str() {
                    ConstraintStrings::WHEN
                    | ConstraintStrings::THEN
                    | ConstraintStrings::WEIGHT
                    | ConstraintStrings::PRIORITY_CLASS => {}
                    _ => bail!(
                        "Unknown key `{key}` in `all_fixed_points : {name}`; expected `when`, `then`, `weight`, or `priority_class`."
                    ),
                }
            }
            let (when, when_soft) = read_comparisons(node, ConstraintStrings::WHEN, name, psbn)?;
            if when_soft {
                bail!(
                    "`all_fixed_points : {name} : when` cannot have `weight` or `priority_class`."
                );
            }
            let (then, then_soft) = read_comparisons(node, ConstraintStrings::THEN, name, psbn)?;
            if then_soft && with_weights {
                bail!(
                    "Weights on `then` comparisons of `all_fixed_points : {name}` are not supported; use a property-level `weight` / `priority_class`."
                );
            }
            if then.is_empty() {
                bail!("`all_fixed_points : {name}` needs at least one `then` comparison.");
            }
            let soft = if with_weights {
                SoftConstraint::read_metadata(node)
                    .map_err(|err| anyhow!("In `all_fixed_points : {name}`: {err}"))?
            } else {
                None
            };
            result.push(AllFixedPoints {
                name: name.clone(),
                when,
                then,
                soft,
            });
        }
        Ok(result)
    }
}

/// Read the comparisons under `node : <role>`, and whether any of them has soft metadata
/// (`weight` / `priority_class`; other keys after the right operand are an error).
fn read_comparisons(
    node: &ModelAnnotation,
    role: &str,
    name: &str,
    psbn: &BooleanNetwork,
) -> Result<(Vec<ValueComparison>, bool), Error> {
    let mut result = Vec::new();
    let mut soft = false;
    let Some(comparisons) = node.get_child(&[role]) else {
        return Ok((result, soft));
    };
    let path = format!("all_fixed_points : {name} : {role}");
    reject_value(comparisons, &path)?;
    for (op, left_node) in sorted_map(comparisons.children()) {
        reject_value(left_node, &format!("{path} : {op}"))?;
        let op = CmpOp::read_from_key(op).map_err(|err| anyhow!("In `{path}`: {err}"))?;
        for (left, right_node) in sorted_map(left_node.children()) {
            reject_value(right_node, &format!("{path} : {op} : {left}"))?;
            if right_node.children().is_empty() {
                bail!("Malformed comparison `{op} : {left}` in `{path}`.");
            }
            for (right, metadata) in sorted_map(right_node.children()) {
                for key in sorted_map(metadata.children()).into_keys() {
                    if key != ConstraintStrings::WEIGHT && key != ConstraintStrings::PRIORITY_CLASS
                    {
                        bail!("Unknown key `{key}` after `{op} : {left} : {right}` in `{path}`.");
                    }
                    soft = true;
                }
                let operand =
                    |key| read_operand(key, psbn).map_err(|err| anyhow!("In `{path}`: {err}"));
                result.push(ValueComparison::new(operand(left)?, op, operand(right)?));
            }
        }
    }
    Ok((result, soft))
}

/// Reject a value on a node that must only have children: an incomplete comparison line (e.g.,
/// `when : equal : a` without the right operand) would otherwise be dropped silently.
fn reject_value(node: &ModelAnnotation, path: &str) -> Result<(), Error> {
    if let Some(value) = node.value()
        && !value.trim().is_empty()
    {
        bail!(
            "Malformed `{path} : {value}`; a comparison is `<op> : <lhs> : <rhs> :` (with the trailing `:`)."
        );
    }
    Ok(())
}

impl AllFixedPoints {
    /// Build the formula templates of this property for the [`AllFixedPointsCegarExtension`], over
    /// a fresh counterexample state ([`FreshStatesEncoder`]) around `encoder` (the perturbation
    /// encoder of `perturbation`, if the property is perturbed).
    pub(crate) fn mk_property(
        &self,
        encoder: &dyn Encoder,
        perturbation: Option<&str>,
    ) -> Result<AllFixedPointsProperty, Error> {
        let problem = encoder.problem();
        let state = AFP_COUNTEREXAMPLE_STATE;
        let encoder = FreshStatesEncoder::new(encoder, &[state]);

        let comparisons = |comparisons: &[ValueComparison]| {
            comparisons
                .iter()
                .map(|it| it.mk_assertion(&encoder))
                .collect::<Result<Vec<_>, _>>()
        };
        let err_in_context = |err: Error| anyhow!("In `all_fixed_points : {}`: {err}", self.name);

        let is_fixed_point = StateIsFixedPoint::new(state)
            .mk_assertion(&encoder)
            .map_err(err_in_context)?;
        let when = comparisons(&self.when).map_err(err_in_context)?;
        let then = comparisons(&self.then).map_err(err_in_context)?;
        let violates_property = Bool::and(&[Bool::and(&when), Bool::and(&then).not()]);
        let label = match perturbation {
            Some(perturbation) => format!("{perturbation} : {}", self.name),
            None => self.name.clone(),
        };

        let counterexample_atoms = encoder
            .atoms(state)
            .iter()
            .map(|(var, atom)| (atom.clone(), problem[*var].domain))
            .collect();

        Ok(AllFixedPointsProperty::new(
            label,
            perturbation.map(str::to_string),
            counterexample_atoms,
            is_fixed_point,
            violates_property,
            self.soft.clone(),
        ))
    }
}

impl InferenceConstraint for AllFixedPoints {
    fn validate(&self, problem: &InferenceProblem) -> Result<(), Error> {
        if self.then.is_empty() {
            bail!(
                "`all_fixed_points : {}` needs at least one `then` comparison.",
                self.name
            );
        }
        for comparison in self.when.iter().chain(&self.then) {
            validate_comparison(comparison, problem)?;
        }
        Ok(())
    }

    /// Nothing is asserted: `ProblemEncoder::prepare` already turned this property into an
    /// [`AllFixedPointsCegarExtension`] property. This only checks that the extension is present,
    /// so that the property is never silently dropped.
    fn assert_self(&self, _encoder: &dyn Encoder, solver: &mut Solver) -> Result<(), Error> {
        if solver
            .find_extension::<AllFixedPointsCegarExtension>()
            .is_none()
        {
            bail!(
                "`all_fixed_points : {}` needs an `AllFixedPointsCegarExtension` (built by `ProblemEncoder::prepare`).",
                self.name
            );
        }

        info!(
            "Asserting: nothing for `all_fixed_points : {}`, CEGAR will enforce it while solving.",
            self.name
        );
        Ok(())
    }

    /// The class of a soft property, whose lemmas are only asserted while solving (so that
    /// `initialize_constraints_and_weights` creates its Z3 objective in class order).
    fn soft_priority_class(&self) -> Option<u32> {
        self.soft.as_ref().map(|(class, _)| *class)
    }
}
