use crate::bn_inference::constraints::{
    ConstraintStrings, RawConstraint, RegulatorIsEssential, RegulatorIsMonotone, SoftConstraint,
    StateComparison, StateIsFixedPoint, ValueComparison, check_perturbation_exists, sorted_map,
};
use crate::bn_inference::{
    DynInferenceConstraint, InferenceConstraint, PerturbationEntry, PerturbationValue,
};
use crate::smt_solver::{AstType, TypedAst};
use biodivine_lib_param_bn::{
    BooleanNetwork, FnUpdate, ModelAnnotation, RegulatoryGraph, VariableId,
};
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Index, IndexMut};
use z3::ast::Bool;
use z3::{Sort, SortKind};

/// Stores input data for a model inference problem without interacting with a solver.
pub struct InferenceProblem {
    /// Collection describing the properties of variables that must appear in the inferred model.
    declared_variables: Vec<VariableData>,
    /// Collection of "named states" that can be referenced by inference constraints
    /// to assert model properties.
    declared_abstract_states: BTreeSet<String>,
    /// Named perturbations. Each map fixes selected variables to a constant or inferred value
    /// while a constraint that names the perturbation is encoded. Candidates are perturbed only
    /// if the solver decides so.
    ///
    /// Regulation perturbations are not supported.
    declared_variable_perturbations: BTreeMap<String, BTreeMap<VariableId, PerturbationEntry>>,
    /// Constraints that the inferred model must satisfy, each with an optional perturbation name.
    ///
    /// A perturbation applies only to constraints that evaluate update functions. Other
    /// constraints (monotonicity, state value assignment, ...) are unchanged by the name.
    inference_constraints: Vec<(DynInferenceConstraint, Option<String>)>,
}

/// A data struct managing known information about one model variable within [`InferenceProblem`].
pub struct VariableData {
    /// Human-readable name of the variable. The uniqueness of variable names is not enforced.
    pub name: String,
    /// An inclusive interval of admissible values for this variable.
    pub domain: (u32, u32),
    /// Regulators of this variable.
    pub regulators: BTreeSet<VariableId>,
    /// Optional concrete update function expression for this variable. Only fully specified
    /// Boolean expressions (no parameters) are supported for now.
    ///
    /// *Support for integer expressions and partial functions will be implemented later.
    /// If an expression depends on an integer regulator, it is considered active if non-zero.*
    pub update_expression: Option<FnUpdate>,
    /// A hidden private field to make sure this struct can only be instantiated by this module.
    _hidden: (),
}

impl VariableData {
    pub fn is_boolean(&self) -> bool {
        self.ast_type() == AstType::Bool
    }

    pub fn is_int(&self) -> bool {
        self.ast_type() == AstType::Int
    }

    pub fn ast_type(&self) -> AstType {
        if self.domain.0 == 0 && self.domain.1 == 1 {
            AstType::Bool
        } else {
            AstType::Int
        }
    }

    pub fn sort(&self) -> Sort {
        match self.ast_type() {
            AstType::Int => Sort::int(),
            AstType::Bool => Sort::bool(),
        }
    }

    pub fn sort_kind(&self) -> SortKind {
        self.ast_type().into()
    }

    pub fn regulators_iter(&self) -> impl Iterator<Item = VariableId> {
        self.regulators.iter().copied()
    }

    pub fn regulator_index(&self, regulator: VariableId) -> Option<usize> {
        self.regulators_iter().position(|r| r == regulator)
    }

    pub fn new_const(&self, name: &str) -> TypedAst {
        self.ast_type().new_const(name)
    }

    pub fn has_update_expression(&self) -> bool {
        self.update_expression.is_some()
    }

    pub fn update_expression(&self) -> Option<&FnUpdate> {
        self.update_expression.as_ref()
    }

    /// A `FnUpdate` can be used as an update expression of [`VariableData`] when:
    ///  - The target [`VariableData`] describes a Boolean variable.
    ///  - It contains no explicit parameters.
    ///  - The expression uses admissible regulator variables.
    pub fn set_update_expression(&mut self, f: FnUpdate) -> Result<(), anyhow::Error> {
        if !self.is_boolean() {
            anyhow::bail!("Concrete update expression can only be applied to Boolean variables.");
        }

        if !f.collect_parameters().is_empty() {
            anyhow::bail!("Invalid update expression: Can't contain explicit parameters.");
        }

        for arg in f.collect_arguments() {
            if !self.regulators.contains(&arg) {
                anyhow::bail!(
                    "Invalid update expression: Variable `{arg:?}` is not a regulator of `{}`.",
                    self.name
                );
            }
        }

        self.update_expression = Some(f);
        Ok(())
    }
}

impl Index<VariableId> for InferenceProblem {
    type Output = VariableData;

    fn index(&self, index: VariableId) -> &Self::Output {
        self.get_variable(index)
            .unwrap_or_else(|| panic!("Variable `{index:?}` not found."))
    }
}

impl IndexMut<VariableId> for InferenceProblem {
    fn index_mut(&mut self, index: VariableId) -> &mut Self::Output {
        self.get_variable_mut(index)
            .unwrap_or_else(|| panic!("Variable `{index:?}` not found."))
    }
}

impl Default for InferenceProblem {
    fn default() -> Self {
        InferenceProblem::new()
    }
}

impl InferenceProblem {
    pub fn new() -> InferenceProblem {
        InferenceProblem {
            declared_variables: vec![],
            declared_abstract_states: Default::default(),
            declared_variable_perturbations: Default::default(),
            inference_constraints: vec![],
        }
    }

    pub fn get_variable(&self, variable: VariableId) -> Option<&VariableData> {
        self.declared_variables.get(variable.to_index())
    }

    pub fn find_variable(&self, name: &str) -> Option<VariableId> {
        self.declared_variables
            .iter()
            .position(|it| it.name == name)
            .map(VariableId::from_index)
    }

    pub fn get_variable_mut(&mut self, variable: VariableId) -> Option<&mut VariableData> {
        if !self.inference_constraints.is_empty() {
            panic!("Cannot update variable data once inference constraint has been added.");
        }
        self.declared_variables.get_mut(variable.to_index())
    }

    pub fn has_state(&self, state: &str) -> bool {
        self.declared_abstract_states.contains(state)
    }

    pub fn has_perturbation(&self, perturbation: &str) -> bool {
        self.declared_variable_perturbations
            .contains_key(perturbation)
    }

    pub fn get_perturbation(
        &self,
        perturbation_name: &str,
    ) -> Option<&BTreeMap<VariableId, PerturbationEntry>> {
        self.declared_variable_perturbations.get(perturbation_name)
    }

    pub fn variables(&self) -> impl Iterator<Item = VariableId> {
        (0..self.declared_variables.len()).map(VariableId::from_index)
    }

    pub fn states(&self) -> impl Iterator<Item = String> {
        self.declared_abstract_states.iter().cloned()
    }

    pub fn perturbations(&self) -> impl Iterator<Item = String> {
        self.declared_variable_perturbations.keys().cloned()
    }

    /// Iterate over all constraints, including their optional perturbation name.
    pub fn constraints(&self) -> impl Iterator<Item = (&dyn InferenceConstraint, &Option<String>)> {
        self.inference_constraints
            .iter()
            .map(|(constraint, perturbation)| (constraint.as_ref(), perturbation))
    }

    /// Declare a new system variable of the inference problem, returning the variable's ID.
    ///
    /// # Panics
    ///
    /// Variables cannot be created or modified once any inference constraint has been added
    /// to this [`InferenceProblem`] instance.
    pub fn declare_variable(&mut self, name: &str, domain: (u32, u32)) -> VariableId {
        if !self.inference_constraints.is_empty() {
            panic!("Cannot update variable data once inference constraint has been added.");
        }

        let data = VariableData {
            name: name.to_string(),
            domain,
            regulators: BTreeSet::default(),
            update_expression: None,
            _hidden: (),
        };
        self.declared_variables.push(data);
        VariableId::from_index(self.declared_variables.len() - 1)
    }

    /// Declare a new abstract state, returning true if the state was created
    /// successfully (false if it already exists).
    pub fn declare_state(&mut self, name: &str) -> bool {
        if self.declared_abstract_states.contains(name) {
            return false;
        }
        self.declared_abstract_states.insert(name.to_string());
        true
    }

    /// Declare a named variable perturbation. Fails if `name` is already declared.
    ///
    /// `perturbation` maps variables to the value that replaces their update function, and
    /// whether the replacement is always applied or only if the solver chooses it.
    /// An empty map is valid. Variables and fixed values are checked against the declared
    /// domains by [`ProblemEncoder::prepare`](crate::bn_inference::ProblemEncoder::prepare).
    pub fn declare_variable_perturbation(
        &mut self,
        name: &str,
        perturbation: BTreeMap<VariableId, PerturbationEntry>,
    ) -> Result<(), anyhow::Error> {
        if self.declared_variable_perturbations.contains_key(name) {
            anyhow::bail!("Perturbation `{name}` is declared more than once");
        }
        self.declared_variable_perturbations
            .insert(name.to_string(), perturbation);
        Ok(())
    }

    /// Check that every perturbed variable exists and every fixed value lies in its domain.
    pub fn validate_perturbations(&self) -> Result<(), anyhow::Error> {
        for (name, perturbation) in &self.declared_variable_perturbations {
            for (var, entry) in perturbation {
                let Some(data) = self.get_variable(*var) else {
                    anyhow::bail!("Variable `{var:?}` in perturbation `{name}` does not exist");
                };
                if let PerturbationValue::Fixed(value) = entry.value {
                    let (min, max) = data.domain;
                    if value < min || value > max {
                        anyhow::bail!(
                            "Value `{value}` of `{}` in perturbation `{name}` is out of bounds (`[{min},{max}]`)",
                            data.name
                        );
                    }
                }
            }
        }
        Ok(())
    }

    /// Assert new inference constraint under the wild-type encoding.
    ///
    /// Note that variables cannot be created or modified once any inference constraint
    /// has been added to this [`InferenceProblem`] instance.
    pub fn assert_constraint<C: InferenceConstraint>(
        &mut self,
        constraint: C,
    ) -> Result<(), anyhow::Error> {
        constraint.validate(self)?;
        self.inference_constraints
            .push((Box::new(constraint), None));
        Ok(())
    }

    /// Same as [`Self::assert_constraint`], but also applies `perturbation` to that constraint.
    pub fn assert_perturbed_constraint<C: InferenceConstraint>(
        &mut self,
        perturbation: &str,
        constraint: C,
    ) -> Result<(), anyhow::Error> {
        check_perturbation_exists(self, perturbation)?;
        constraint.validate(self)?;
        self.inference_constraints
            .push((Box::new(constraint), Some(perturbation.to_string())));
        Ok(())
    }

    /// Assert new dynamic inference constraint under the wild-type encoding.
    ///
    /// Note that variables cannot be created or modified once any inference constraint
    /// has been added to this [`InferenceProblem`] instance.
    pub fn assert_dyn_constraint(
        &mut self,
        constraint: DynInferenceConstraint,
    ) -> Result<(), anyhow::Error> {
        constraint.validate(self)?;
        self.inference_constraints.push((constraint, None));
        Ok(())
    }

    /// Same as [`Self::assert_dyn_constraint`], but also applies `perturbation` to that constraint.
    pub fn assert_perturbed_dyn_constraint(
        &mut self,
        perturbation: &str,
        constraint: DynInferenceConstraint,
    ) -> Result<(), anyhow::Error> {
        check_perturbation_exists(self, perturbation)?;
        constraint.validate(self)?;
        self.inference_constraints
            .push((constraint, Some(perturbation.to_string())));
        Ok(())
    }

    /// Completely initialize the [`InferenceProblem`] from the given [`RegulatoryGraph`],
    /// declaring all variables as Boolean and using their declared regulations. All update
    /// functions are considered uninterpreted.
    pub fn from_regulatory_graph(rg: &RegulatoryGraph) -> Result<InferenceProblem, anyhow::Error> {
        let mut inference_problem = InferenceProblem::new();

        // Declare all variables:
        for var in rg.variables() {
            let var_p = inference_problem.declare_variable(rg.get_variable_name(var), (0, 1));
            assert_eq!(var_p, var);
        }

        inference_problem.initialize_regulatory_graph(rg)?;
        Ok(inference_problem)
    }

    /// Completely initialize the [`InferenceProblem`] using the given [`BooleanNetwork`],
    /// including all Boolean variables, regulations, regulatory constraints and fully
    /// specified functions.
    pub fn from_partially_specified_network(
        psbn: &BooleanNetwork,
    ) -> Result<InferenceProblem, anyhow::Error> {
        let mut inference_problem = InferenceProblem::new();

        // Declare all variables:
        for var in psbn.variables() {
            let var_p = inference_problem.declare_variable(psbn.get_variable_name(var), (0, 1));
            assert_eq!(var_p, var);
        }

        inference_problem.initialize_regulations(psbn.as_graph())?;
        inference_problem.initialize_update_expressions(psbn)?;
        inference_problem.initialize_regulation_constraints(psbn.as_graph())?;
        Ok(inference_problem)
    }

    /// Initialize regulations between variables based on the provided [`RegulatoryGraph`],
    /// including all regulation constraints.
    ///
    /// Compared to [`Self::from_regulatory_graph`], this can be used as a helper function
    /// when you want to use a specific graph, but with different variable domains.
    pub fn initialize_regulatory_graph(
        &mut self,
        rg: &RegulatoryGraph,
    ) -> Result<(), anyhow::Error> {
        self.initialize_regulations(rg)?;
        self.initialize_regulation_constraints(rg)?;
        Ok(())
    }

    /// Initialize the regulators of each variable according to the provided [`RegulatoryGraph`],
    /// (does not assert any monotonicity or essentiality constraints).
    pub fn initialize_regulations(&mut self, rg: &RegulatoryGraph) -> Result<(), anyhow::Error> {
        // Declare all regulations:
        for reg in rg.regulations() {
            self[reg.target].regulators.insert(reg.regulator);
        }

        Ok(())
    }

    /// Initialize the regulation constraints (monotonicity and essentiality) with the assumption
    /// that all relevant regulations already exist.
    pub fn initialize_regulation_constraints(
        &mut self,
        rg: &RegulatoryGraph,
    ) -> Result<(), anyhow::Error> {
        // Declare all monotonic inputs (these need to go first):
        for c in RegulatorIsMonotone::read_from(rg) {
            self.assert_constraint(c)?;
        }

        // Declare all essential inputs:
        for c in RegulatorIsEssential::read_from(rg) {
            self.assert_constraint(c)?;
        }

        Ok(())
    }

    /// Initialize update expressions using the update functions of the provided [`BooleanNetwork`].
    ///
    /// All affected variables and regulations must be declared at this point (see also
    /// [`Self::from_regulatory_graph`] and [`Self::initialize_regulatory_graph`]).
    ///
    /// All function expression must only use declared regulators and must be fully specified
    /// (no explicit parameters inside update expressions).
    pub fn initialize_update_expressions(
        &mut self,
        bn: &BooleanNetwork,
    ) -> Result<(), anyhow::Error> {
        for var in bn.variables() {
            if let Some(expression) = bn.get_update_function(var) {
                // As a compatibility measure, we allow the network to also contain explicit
                // parameters as long as (a) the whole expression is just the parameter;
                // (b) the parameter is not used anywhere else; (c) it uses declared variable
                // regulators as its arguments.
                if Self::check_redundant_expression(var, expression, bn) {
                    continue;
                }

                self[var].set_update_expression(expression.clone())?;
            }
        }

        Ok(())
    }

    /// Internal utility helper to check if an explicit expression is equivalent to an
    /// implicit parameter (i.e., a missing update function).
    fn check_redundant_expression(
        var: VariableId,
        expression: &FnUpdate,
        bn: &BooleanNetwork,
    ) -> bool {
        if let FnUpdate::Param(id, args) = expression {
            // The parameter is not redundant if it appears in more than one function:
            for check_var in bn.variables() {
                if check_var == var {
                    continue;
                }
                if let Some(check_expression) = bn.get_update_function(check_var)
                    && check_expression.contains_parameter(*id)
                {
                    return false; // This parameter appears in multiple expressions.
                }
            }

            // The parameter is not redundant if its arguments are not variables:
            let mut var_args = BTreeSet::new();
            for arg in args {
                if let Some(v) = arg.as_var() {
                    var_args.insert(v);
                } else {
                    return false;
                }
            }

            // The parameter is not redundant if it uses different regulators:
            let declared = BTreeSet::from_iter(bn.as_graph().regulators(var));
            if declared != var_args {
                return false;
            }

            true
        } else {
            // This is not a parameter, meaning the expression is not redundant.
            false
        }
    }

    /// Read all constraints from an annotated `.aeon` file, **ignoring** any weights
    /// and priority classes, and assert them into the provided inference problem.
    ///
    /// This assumes that [`Self::initialize_regulatory_graph`] (or [`Self::from_regulatory_graph`])
    /// was already called on to populate the inference problem with variables and regulations.
    pub fn initialize_constraints(
        &mut self,
        psbn: &BooleanNetwork,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        // First, go through all state and perturbation declarations:
        self.initialize_state_declarations(annotation)?;
        self.initialize_perturbation_declarations(annotation)?;

        // Then go through different types of constraints, parse them, and assert them
        // (first for the wild type, then for perturbations).

        for (c, _meta) in StateComparison::read_from(annotation)? {
            self.assert_constraint(c)?;
        }

        for (c, _meta) in StateIsFixedPoint::read_from(annotation)? {
            self.assert_constraint(c)?;
        }

        for (c, _meta) in ValueComparison::read_from(psbn, annotation)? {
            self.assert_constraint(c)?;
        }

        self.assert_perturbed_annotations(psbn, annotation, false)?;

        Ok(())
    }

    fn initialize_state_declarations(
        &mut self,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        if let Some(declarations) =
            annotation.get_value(&[ConstraintStrings::STATE, ConstraintStrings::DECLARE])
        {
            for name in declarations.lines() {
                if !self.declare_state(name) {
                    anyhow::bail!("State `{name}` is declared more than once.");
                }
            }
        }
        Ok(())
    }

    /// Read `perturbation : declare` names and entries, then the `perturbation : candidate`
    /// entries of the declared perturbations.
    fn initialize_perturbation_declarations(
        &mut self,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        let declare = [ConstraintStrings::PERTURBATION, ConstraintStrings::DECLARE];
        let candidate = [
            ConstraintStrings::PERTURBATION,
            ConstraintStrings::CANDIDATE,
        ];
        let names = annotation
            .get_value(&declare)
            .map(|it| it.lines().collect::<Vec<_>>())
            .unwrap_or_default();

        // Candidate variables can only extend a declared perturbation.
        let candidate_names = annotation
            .get_child(&candidate)
            .map(|it| {
                let mut names = it.children().keys().cloned().collect::<BTreeSet<_>>();
                names.extend(
                    it.value()
                        .into_iter()
                        .flat_map(|v| v.lines().map(String::from)),
                );
                names
            })
            .unwrap_or_default();
        for name in &candidate_names {
            if !names.contains(&name.as_str()) {
                anyhow::bail!(
                    "Perturbation `{name}` has candidates but is not declared with `perturbation : declare : {name}`"
                );
            }
        }

        for name in names {
            let mut perturbation = BTreeMap::new();
            if let Some(entries) = annotation.get_child(&[declare[0], declare[1], name]) {
                for (variable, value) in self.parse_perturbation_entries(name, entries)? {
                    perturbation.insert(variable, PerturbationEntry::must(value));
                }
            }
            if let Some(entries) = annotation.get_child(&[candidate[0], candidate[1], name]) {
                for (variable, value) in self.parse_perturbation_entries(name, entries)? {
                    if perturbation.contains_key(&variable) {
                        anyhow::bail!(
                            "Variable `{}` in perturbation `{name}` is both declared and a candidate",
                            self[variable].name
                        );
                    }
                    perturbation.insert(variable, PerturbationEntry::may(value));
                }
            }
            // A perturbation without entries is useless, but valid.
            self.declare_variable_perturbation(name, perturbation)?;
        }
        Ok(())
    }

    /// Parse the `<variable> : <value>` children of one perturbation section.
    fn parse_perturbation_entries(
        &self,
        name: &str,
        entries: &ModelAnnotation,
    ) -> Result<Vec<(VariableId, PerturbationValue)>, anyhow::Error> {
        let mut result = Vec::new();
        for (child_name, child_annotation) in sorted_map(entries.children()) {
            let Some(variable) = self.find_variable(child_name) else {
                anyhow::bail!("Variable `{child_name}` in perturbation `{name}` does not exist");
            };
            let value = child_annotation.value().cloned().unwrap_or_default();
            let Ok(value) = value.parse::<PerturbationValue>() else {
                anyhow::bail!(
                    "Value `{value}` of `{child_name}` in `{name}` is not a number or `?`"
                );
            };
            result.push((variable, value));
        }
        Ok(result)
    }

    /// Read `state` comparison, fixed-point, and value-comparison constraints under each
    /// `perturbed / <name>` child and assert them in that perturbation context.
    fn assert_perturbed_annotations(
        &mut self,
        psbn: &BooleanNetwork,
        annotation: &ModelAnnotation,
        with_weights: bool,
    ) -> Result<(), anyhow::Error> {
        for perturbation in Vec::from_iter(self.perturbations()) {
            let Some(annotation) =
                annotation.get_child(&[ConstraintStrings::PERTURBED, perturbation.as_str()])
            else {
                continue;
            };

            for (c, meta) in StateComparison::read_from(annotation)? {
                self.assert_parsed_constraint(perturbation.as_str(), c, meta, with_weights)?;
            }
            for (c, meta) in StateIsFixedPoint::read_from(annotation)? {
                self.assert_parsed_constraint(perturbation.as_str(), c, meta, with_weights)?;
            }
            for (c, meta) in ValueComparison::read_from(psbn, annotation)? {
                self.assert_parsed_constraint(perturbation.as_str(), c, meta, with_weights)?;
            }
        }
        Ok(())
    }

    /// Assert a parsed constraint under the named perturbation.
    fn assert_parsed_constraint<C>(
        &mut self,
        perturbation: &str,
        constraint: C,
        meta: &ModelAnnotation,
        with_weights: bool,
    ) -> Result<(), anyhow::Error>
    where
        C: crate::bn_inference::SimpleInferenceConstraint + InferenceConstraint + 'static,
    {
        if with_weights {
            self.assert_perturbed_dyn_constraint(
                perturbation,
                SoftConstraint::wrap_if_soft(constraint, meta)?,
            )?;
        } else {
            self.assert_perturbed_constraint(perturbation, constraint)?;
        }
        Ok(())
    }

    /// Read all constraints from an annotated `.aeon` file, including any weights
    /// and priority classes, and assert them into the provided inference problem.
    ///
    /// This assumes that [`Self::initialize_regulatory_graph`] (or [`Self::from_regulatory_graph`])
    /// was already called on this inference problem.
    pub fn initialize_constraints_and_weights(
        &mut self,
        psbn: &BooleanNetwork,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        // First, go through all state and perturbation declarations:
        self.initialize_state_declarations(annotation)?;
        self.initialize_perturbation_declarations(annotation)?;

        // Then go through different types of constraints, parse them, and assert them.

        for (c, meta) in StateComparison::read_from(annotation)? {
            self.assert_dyn_constraint(SoftConstraint::wrap_if_soft(c, meta)?)?;
        }

        for (c, meta) in StateIsFixedPoint::read_from(annotation)? {
            self.assert_dyn_constraint(SoftConstraint::wrap_if_soft(c, meta)?)?;
        }

        for (c, meta) in ValueComparison::read_from(psbn, annotation)? {
            self.assert_dyn_constraint(SoftConstraint::wrap_if_soft(c, meta)?)?;
        }

        self.assert_perturbed_annotations(psbn, annotation, true)?;

        // TODO:
        //  A hack that enforces proper ordering of soft constraints.
        //  Later implementations should probably just introduce priority class
        //  as a property on all constraints and use it to introduce them in sorted order.
        //  This way, if someone wants to later do a "custom soft constraint", it may clash
        //  with this countermeasure. Also, this is something that should really be done by the
        //  encoder, assuming we ever get to some additional refactoring in there.

        let mut existing_priority_classes = BTreeSet::new();
        for (c, _) in &self.inference_constraints {
            let Some(c) = c.downcast_ref::<SoftConstraint>() else {
                continue;
            };
            existing_priority_classes.insert(c.priority_class);
        }

        for priority_class in existing_priority_classes.iter().rev() {
            let do_nothing = SoftConstraint::with_weight_and_class(
                RawConstraint::from(Bool::from_bool(true)),
                BigRational::zero(),
                *priority_class,
            );

            self.inference_constraints
                .insert(0, (Box::new(do_nothing), None));
        }

        Ok(())
    }
}
