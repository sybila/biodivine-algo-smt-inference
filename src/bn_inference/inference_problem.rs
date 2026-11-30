use crate::bn_inference::constraints::{
    AllFixedPoints, ComparedValue, ConstraintStrings, ParsedComparison, RawConstraint,
    RegulatorIsEssential, RegulatorIsMonotone, SoftConstraint, SpaceIsTrapSpace, StateComparison,
    StateIsFixedPoint, check_perturbation_exists, read_comparisons, sorted_map,
};
use crate::bn_inference::{
    DynInferenceConstraint, InferenceConstraint, PerturbationEntry, PerturbationMode,
    PerturbationValue, PerturbedElement, Space,
};
use crate::smt_solver::{AstType, TypedAst};
use biodivine_lib_param_bn::{
    BooleanNetwork, FnUpdate, ModelAnnotation, RegulatoryGraph, VariableId,
};
use log::warn;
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
    /// Named spaces. The two bound states of each space are also declared states.
    declared_spaces: BTreeMap<String, Space>,
    /// Named perturbations. Each map fixes selected elements (variable outputs, or a regulator
    /// argument of an update function) to a constant or inferred value. Some perturbations may
    /// be candidates: the solver decides whether to apply them.
    declared_perturbations: BTreeMap<String, BTreeMap<PerturbedElement, PerturbationEntry>>,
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

    /// Iterate over the regulators of this variable, in the argument order of its
    /// update function.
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
            declared_spaces: Default::default(),
            declared_perturbations: Default::default(),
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

    /// The domains of the regulators of `variable`, in the argument order of its update function.
    ///
    /// The order depends on the `VariableData::regulators_iter` order.
    pub fn regulator_domains(&self, variable: VariableId) -> Vec<(u32, u32)> {
        self[variable]
            .regulators_iter()
            .map(|regulator| self[regulator].domain)
            .collect()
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
        self.declared_perturbations.contains_key(perturbation)
    }

    pub fn get_perturbation(
        &self,
        perturbation_name: &str,
    ) -> Option<&BTreeMap<PerturbedElement, PerturbationEntry>> {
        self.declared_perturbations.get(perturbation_name)
    }

    pub fn variables(&self) -> impl Iterator<Item = VariableId> {
        (0..self.declared_variables.len()).map(VariableId::from_index)
    }

    /// All declared states, including the bound states of spaces.
    pub fn states(&self) -> impl Iterator<Item = String> {
        self.declared_abstract_states.iter().cloned()
    }

    /// All states apart from those that were declared as bound states of a space
    /// (see [`Self::declare_space`]).
    pub fn non_space_states(&self) -> impl Iterator<Item = String> {
        self.states().filter(|state| !self.is_space_bound(state))
    }

    /// Whether `state` was declared as the lower or upper bound state of a
    /// space (see [`Self::declare_space`]).
    pub fn is_space_bound(&self, state: &str) -> bool {
        self.declared_spaces
            .values()
            .any(|space| space.low() == state || space.high() == state)
    }

    /// Get the space with the given name.
    pub fn get_space(&self, space: &str) -> Option<&Space> {
        self.declared_spaces.get(space)
    }

    /// All declared spaces.
    pub fn spaces(&self) -> impl Iterator<Item = String> {
        self.declared_spaces.keys().cloned()
    }

    pub fn perturbations(&self) -> impl Iterator<Item = String> {
        self.declared_perturbations.keys().cloned()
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

    /// Declare a named space together with its two bound states (see [`Space`]).
    ///
    /// # Errors
    ///
    /// Fails if `name` is not an identifier, if the space is already declared, or if one of
    /// its bound states is already a declared state.
    pub fn declare_space(&mut self, name: &str) -> Result<(), anyhow::Error> {
        Self::check_identifier("Space", name)?;
        if self.declared_spaces.contains_key(name) {
            anyhow::bail!("Space `{name}` is declared more than once");
        }
        let space = Space::new(name);
        for state in [space.low(), space.high()] {
            if self.has_state(state) {
                anyhow::bail!(
                    "State `{state}` is already declared, but space `{name}` needs it as a bound"
                );
            }
        }

        self.declare_state(space.low());
        self.declare_state(space.high());
        self.declared_spaces.insert(name.to_string(), space);
        Ok(())
    }

    /// Check that a problem with spaces has only Boolean variables (spaces are **Boolean only**).
    pub fn validate_spaces(&self) -> Result<(), anyhow::Error> {
        if self.declared_spaces.is_empty() {
            return Ok(());
        }

        if let Some(variable) = self.declared_variables.iter().find(|it| !it.is_boolean()) {
            anyhow::bail!(
                "Spaces are currently only supported in Boolean models, but variable `{}` has the domain `[{},{}]`",
                variable.name,
                variable.domain.0,
                variable.domain.1
            );
        }
        Ok(())
    }

    /// Declare a named perturbation. Fails if `name` is already declared.
    ///
    /// `perturbation` maps perturbed elements (a variable's update output, or one regulator
    /// argument of one update function) to the replacement value, and whether the replacement
    /// is always applied or only if the solver chooses it. An empty map is valid. Elements and
    /// fixed values have to be checked by [`Self::validate_perturbations`].
    pub fn declare_perturbation(
        &mut self,
        name: &str,
        perturbation: BTreeMap<PerturbedElement, PerturbationEntry>,
    ) -> Result<(), anyhow::Error> {
        Self::check_perturbation_name(name)?;
        if self.declared_perturbations.contains_key(name) {
            anyhow::bail!("Perturbation `{name}` is declared more than once");
        }
        self.declared_perturbations
            .insert(name.to_string(), perturbation);
        Ok(())
    }

    /// A name of the given `kind` (e.g., `Perturbation`) must be a valid identifier: it is
    /// used as an annotation key, in projections, and in SMT symbol names.
    ///
    /// *Valid identifiers* start with a letter or `_` and contain only letters, digits, and `_`.
    fn check_identifier(kind: &str, name: &str) -> Result<(), anyhow::Error> {
        let mut chars = name.chars();
        let is_identifier = chars
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_');
        if !is_identifier {
            anyhow::bail!(
                "{kind} name `{name}` must start with a letter or `_` and contain only letters, digits, and `_`"
            );
        }
        Ok(())
    }

    /// A perturbation name must be a valid identifier ([`Self::check_identifier`]), and `declare`
    /// is reserved.
    fn check_perturbation_name(name: &str) -> Result<(), anyhow::Error> {
        Self::check_identifier("Perturbation", name)?;
        if name == ConstraintStrings::DECLARE {
            anyhow::bail!("Perturbation name `declare` is reserved");
        }
        Ok(())
    }

    /// Check that every perturbed element is valid and every fixed value lies in its domain.
    ///
    /// A regulation must be an existing regulation, and its target must not be a variable that
    /// the same perturbation must perturb (its update output would ignore the regulation).
    pub fn validate_perturbations(&self) -> Result<(), anyhow::Error> {
        for (name, perturbation) in &self.declared_perturbations {
            for (element, entry) in perturbation {
                if let PerturbedElement::Regulation { regulator, target } = element {
                    let (Some(_), Some(target_data)) =
                        (self.get_variable(*regulator), self.get_variable(*target))
                    else {
                        anyhow::bail!(
                            "Regulation `{regulator:?} -> {target:?}` in perturbation `{name}` uses an unknown variable"
                        );
                    };
                    if !target_data.regulators.contains(regulator) {
                        anyhow::bail!(
                            "`{}` in perturbation `{name}` is not a regulation of the network",
                            element.name(self)
                        );
                    }
                    let target_perturbation =
                        perturbation.get(&PerturbedElement::Variable(*target));
                    if target_perturbation.is_some_and(|it| it.mode == PerturbationMode::Must) {
                        anyhow::bail!(
                            "`{}` in perturbation `{name}` has no effect, because `{}` must be perturbed",
                            element.name(self),
                            target_data.name
                        );
                    }
                }
                let variable = element.value_variable();
                let Some(data) = self.get_variable(variable) else {
                    anyhow::bail!(
                        "Variable `{variable:?}` in perturbation `{name}` does not exist"
                    );
                };
                if let PerturbationValue::Fixed(value) = entry.value {
                    let (min, max) = data.domain;
                    if value < min || value > max {
                        anyhow::bail!(
                            "Value `{value}` of `{}` in perturbation `{name}` is out of bounds (`[{min},{max}]`)",
                            element.name(self)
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
    ///
    /// Regulation constraints ([`RegulatorIsEssential`], [`RegulatorIsMonotone`]) are rejected,
    /// because they constrain the main (unperturbed) network.
    pub fn assert_perturbed_constraint<C: InferenceConstraint>(
        &mut self,
        perturbation: &str,
        constraint: C,
    ) -> Result<(), anyhow::Error> {
        self.assert_perturbed_dyn_constraint(perturbation, Box::new(constraint))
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
    ///
    /// Currently, regulation constraints ([`RegulatorIsEssential`], [`RegulatorIsMonotone`]) can
    /// only be asserted on the unperturbed network, so they are rejected here.
    pub fn assert_perturbed_dyn_constraint(
        &mut self,
        perturbation: &str,
        constraint: DynInferenceConstraint,
    ) -> Result<(), anyhow::Error> {
        check_perturbation_exists(self, perturbation)?;
        let wild_type_constraint = if constraint.downcast_ref::<RegulatorIsEssential>().is_some() {
            Some("RegulatorIsEssential")
        } else if constraint.downcast_ref::<RegulatorIsMonotone>().is_some() {
            Some("RegulatorIsMonotone")
        } else {
            None
        };
        if let Some(kind) = wild_type_constraint {
            anyhow::bail!(
                "`{kind}` cannot be asserted under perturbation `{perturbation}`; it applies to the unperturbed network"
            );
        }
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
        // Legacy `#! fix` annotations first, then the state, space, and perturbation declarations,
        // then legacy `#! trap` annotations.
        // Spaces follow after the states, so that `declare_space` reports a clash with declared
        // states.
        self.initialize_json_fixed_points(annotation)?;
        self.initialize_state_declarations(annotation)?;
        self.initialize_space_declarations(annotation)?;
        self.initialize_perturbation_declarations(annotation)?;
        self.initialize_json_trap_spaces(annotation)?;

        // Then go through different types of constraints, parse them, and assert them
        // (first for the wild type, then for perturbations).

        for (c, _meta) in StateComparison::read_from(annotation)? {
            self.assert_constraint(c)?;
        }

        for (c, _meta) in StateIsFixedPoint::read_from(annotation)? {
            self.assert_constraint(c)?;
        }

        for (c, meta) in read_comparisons(psbn, annotation)? {
            self.assert_dyn_constraint(c.into_constraint(meta, false)?)?;
        }

        for c in SpaceIsTrapSpace::read_from(annotation)? {
            self.assert_constraint(c)?;
        }

        for c in AllFixedPoints::read_from(psbn, annotation, false)? {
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

    /// Read the native space declarations `space : declare : <name>` ([`Self::declare_space`]).
    /// The other keys of `space` are only `trap_space` (read with the other constraints, see
    /// [`SpaceIsTrapSpace::read_from`]); variables are bound by space comparisons
    /// ([`read_comparisons`]).
    fn initialize_space_declarations(
        &mut self,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        let Some(root) = annotation.get_child(&[ConstraintStrings::SPACE]) else {
            return Ok(());
        };

        // `space` can currently only contain keys `declare` and `trap_space`, nothing else.
        if let Some(value) = root.value() {
            anyhow::bail!(
                "Unexpected value `{value}` in `space`; expected `space : declare : <name>` or `space : trap_space : <name> :`"
            );
        }
        if let Some(key) = sorted_map(root.children())
            .into_keys()
            .find(|key| *key != ConstraintStrings::DECLARE && *key != ConstraintStrings::TRAP_SPACE)
        {
            anyhow::bail!(
                "Unexpected `{key}` in `space`; expected `declare` or `trap_space` (bind variables with `comparison : in : #<space>/<variable> : <values>`)"
            );
        }

        if let Some(declare) = root.get_child(&[ConstraintStrings::DECLARE]) {
            // There are no entries in `space : declare : {name}`, so we can bail if there is one.
            if let Some(name) = sorted_map(declare.children()).into_keys().next() {
                anyhow::bail!(
                    "`space : declare : {name}` takes no entries; bind variables with `comparison : in : #{name}/<variable> : <values>`"
                );
            }
            for name in declare.value().map(|it| it.lines()).into_iter().flatten() {
                self.declare_space(name)?;
            }
        }
        Ok(())
    }

    /// Read the perturbation names from `perturbation : declare`, then the entries of each
    /// name from `perturbation : <name> : <must|may> : <variable|regulation> : …`.
    fn initialize_perturbation_declarations(
        &mut self,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        let Some(root) = annotation.get_child(&[ConstraintStrings::PERTURBATION]) else {
            return Ok(());
        };
        if let Some(value) = root.value() {
            anyhow::bail!(
                "Unexpected value `{value}` in `perturbation`; expected `perturbation : declare : <name>` or `perturbation : <name> : …`"
            );
        }

        let names = root
            .get_value(&[ConstraintStrings::DECLARE])
            .map(|it| it.lines().collect::<Vec<_>>())
            .unwrap_or_default();
        for name in &names {
            Self::check_perturbation_name(name)?;
        }
        if let Some(declare) = root.get_child(&[ConstraintStrings::DECLARE])
            && let Some(name) = sorted_map(declare.children()).into_keys().next()
        {
            anyhow::bail!(
                "`perturbation : declare : {name}` takes no entries; list them as `perturbation : {name} : <must|may> : <variable|regulation> : …`"
            );
        }

        for key in sorted_map(root.children()).into_keys() {
            if key == ConstraintStrings::DECLARE || names.contains(&key.as_str()) {
                continue;
            }
            anyhow::bail!(
                "`perturbation : {key}` is not a declared perturbation; declare it with `perturbation : declare : {key}`"
            );
        }

        for name in names {
            let mut perturbation = BTreeMap::new();
            if let Some(node) = root.get_child(&[name]) {
                self.parse_perturbation(name, node, &mut perturbation)?;
            }
            // A perturbation without entries is useless, but valid.
            self.declare_perturbation(name, perturbation)?;
        }
        Ok(())
    }

    /// Parse the `<must|may> : <variable|regulation> : …` entries of the perturbation `name`.
    fn parse_perturbation(
        &self,
        name: &str,
        node: &ModelAnnotation,
        perturbation: &mut BTreeMap<PerturbedElement, PerturbationEntry>,
    ) -> Result<(), anyhow::Error> {
        if let Some(value) = node.value() {
            anyhow::bail!(
                "Unexpected value `{value}` in `perturbation : {name}`; expected `must` or `may`"
            );
        }
        for (mode_key, mode_node) in sorted_map(node.children()) {
            let mode = match mode_key.as_str() {
                ConstraintStrings::MUST => PerturbationMode::Must,
                ConstraintStrings::MAY => PerturbationMode::May,
                other => anyhow::bail!(
                    "Unknown key `{other}` in `perturbation : {name}`; expected `must` or `may`"
                ),
            };
            if let Some(value) = mode_node.value() {
                anyhow::bail!(
                    "Unexpected value `{value}` in `perturbation : {name} : {mode_key}`; expected `variable` or `regulation`"
                );
            }
            for (kind_key, kind_node) in sorted_map(mode_node.children()) {
                let path = format!("perturbation : {name} : {mode_key} : {kind_key}");
                if let Some(value) = kind_node.value() {
                    anyhow::bail!(
                        "Unexpected value `{value}` in `{path}`; a key and a value are expected"
                    );
                }
                let mut insert = |element: PerturbedElement, value: PerturbationValue| {
                    let entry = PerturbationEntry { value, mode };
                    if perturbation.insert(element, entry).is_some() {
                        anyhow::bail!(
                            "`{}` in perturbation `{name}` is listed under both `must` and `may`",
                            element.name(self)
                        );
                    }
                    Ok(())
                };
                match kind_key.as_str() {
                    ConstraintStrings::VARIABLE => {
                        for (variable, value) in self.parse_perturbation_entries(name, kind_node)? {
                            insert(PerturbedElement::Variable(variable), value)?;
                        }
                    }
                    ConstraintStrings::REGULATION => {
                        for (regulator_name, targets) in sorted_map(kind_node.children()) {
                            let Some(regulator) = self.find_variable(regulator_name) else {
                                anyhow::bail!(
                                    "Variable `{regulator_name}` in perturbation `{name}` does not exist"
                                );
                            };
                            if let Some(value) = targets.value() {
                                anyhow::bail!(
                                    "Regulation from `{regulator_name}` in `{path}` has value `{value}` but no target; use `{path} : <regulator> : <target> : <value>`"
                                );
                            }
                            for (target, value) in self.parse_perturbation_entries(name, targets)? {
                                insert(PerturbedElement::Regulation { regulator, target }, value)?;
                            }
                        }
                    }
                    other => anyhow::bail!(
                        "Unknown key `{other}` in `perturbation : {name} : {mode_key}`; expected `variable` or `regulation`"
                    ),
                }
            }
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
            if !child_annotation.children().is_empty() {
                anyhow::bail!(
                    "Variable `{child_name}` in perturbation `{name}` has more keys than expected; a regulation is listed under `regulation`"
                );
            }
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

    /// Assert all constraints that appear under some perturbation (prefixed by
    /// `perturbed / <name>`) in that perturbation's context.
    ///
    /// A perturbation only changes update functions, so it plays no role in a constraint that
    /// involves none: a state comparison, a value comparison without `$<variable>/<state>`, or a
    /// space comparison. Such a constraint is the same as for the wild type; it is allowed, with a
    /// warning.
    fn assert_perturbed_annotations(
        &mut self,
        psbn: &BooleanNetwork,
        annotation: &ModelAnnotation,
        with_weights: bool,
    ) -> Result<(), anyhow::Error> {
        self.check_perturbed_annotations(annotation)?;
        for perturbation in Vec::from_iter(self.perturbations()) {
            let Some(annotation) =
                annotation.get_child(&[ConstraintStrings::PERTURBED, perturbation.as_str()])
            else {
                continue;
            };

            for (c, meta) in StateComparison::read_from(annotation)? {
                Self::warn_perturbation_plays_no_role(&perturbation, &format!("`{c}`"));
                self.assert_parsed_constraint(perturbation.as_str(), c, meta, with_weights)?;
            }
            for (c, meta) in StateIsFixedPoint::read_from(annotation)? {
                self.assert_parsed_constraint(perturbation.as_str(), c, meta, with_weights)?;
            }
            for (c, meta) in read_comparisons(psbn, annotation)? {
                if let Some(description) = self.describe_without_update(&c) {
                    Self::warn_perturbation_plays_no_role(&perturbation, &description);
                }
                let c = c.into_constraint(meta, with_weights)?;
                self.assert_perturbed_dyn_constraint(perturbation.as_str(), c)?;
            }
            for c in AllFixedPoints::read_from(psbn, annotation, with_weights)? {
                self.assert_perturbed_constraint(perturbation.as_str(), c)?;
            }

            let trap_spaces = SpaceIsTrapSpace::read_from(annotation)
                .map_err(|err| anyhow::anyhow!("`perturbed : {perturbation}`: {err}"))?;
            for c in trap_spaces {
                self.assert_perturbed_constraint(perturbation.as_str(), c)?;
            }
        }
        Ok(())
    }

    /// Warn that this `constraint` under `perturbed : <perturbation>` reads no update function,
    /// so the `perturbation` plays no role in it.
    fn warn_perturbation_plays_no_role(perturbation: &str, constraint: &str) {
        warn!(
            "`perturbed : {perturbation}`: {constraint} reads no update function, so the perturbation plays no role in it."
        );
    }

    /// A description of `comparison` for the warning [`Self::warn_perturbation_plays_no_role`],
    /// which is needed if the perturbed constraint reads no update function, i.e., the perturbation
    /// is irrelevant. Returns `None` if the constraint reads an update function, and
    /// `Some(description)` otherwise.
    fn describe_without_update(&self, comparison: &ParsedComparison) -> Option<String> {
        match comparison {
            ParsedComparison::Value(c) if c.reads_update_function() => None,
            ParsedComparison::Value(c) => {
                let left = self.compared_value_name(&c.left);
                let right = self.compared_value_name(&c.right);
                Some(format!("`{left} {} {right}`", c.op))
            }
            ParsedComparison::SpaceBinding(c) => {
                let bindings = c.allowed_values().iter().map(|(variable, space_values)| {
                    let space_values = Vec::from_iter(space_values.iter().map(ToString::to_string));
                    let name = &self[*variable].name;
                    format!("`#{}/{name} in {{{}}}`", c.space(), space_values.join(", "))
                });
                Some(Vec::from_iter(bindings).join(", "))
            }
        }
    }

    /// The name of a compared value for messages: variable names instead of ids.
    fn compared_value_name(&self, value: &ComparedValue) -> String {
        match value {
            ComparedValue::Constant(constant) => constant.to_string(),
            ComparedValue::VariableInState(state, variable) => {
                format!("{state}/{}", self[*variable].name)
            }
            ComparedValue::UpdateFunctionOutputInState(state, variable) => {
                format!("${}/{state}", self[*variable].name)
            }
        }
    }

    /// Check that every `perturbed : <name>` block names a declared perturbation, so that a
    /// misspelled name is not silently ignored.
    fn check_perturbed_annotations(
        &self,
        annotation: &ModelAnnotation,
    ) -> Result<(), anyhow::Error> {
        let Some(root) = annotation.get_child(&[ConstraintStrings::PERTURBED]) else {
            return Ok(());
        };
        for name in sorted_map(root.children()).into_keys() {
            if !self.has_perturbation(name) {
                anyhow::bail!(
                    "`perturbed : {name}` is not a declared perturbation; declare it with `perturbation : declare : {name}`"
                );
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
        // Legacy `#! fix` annotations first, then the state, space, and perturbation declarations,
        // then legacy `#! trap` annotations.
        // Spaces follow after the states, so that `declare_space` reports a clash with declared
        // states.
        self.initialize_json_fixed_points(annotation)?;
        self.initialize_state_declarations(annotation)?;
        self.initialize_space_declarations(annotation)?;
        self.initialize_perturbation_declarations(annotation)?;
        self.initialize_json_trap_spaces(annotation)?;

        // Then go through different types of constraints, parse them, and assert them.

        for (c, meta) in StateComparison::read_from(annotation)? {
            self.assert_dyn_constraint(SoftConstraint::wrap_if_soft(c, meta)?)?;
        }

        for (c, meta) in StateIsFixedPoint::read_from(annotation)? {
            self.assert_dyn_constraint(SoftConstraint::wrap_if_soft(c, meta)?)?;
        }

        for (c, meta) in read_comparisons(psbn, annotation)? {
            self.assert_dyn_constraint(c.into_constraint(meta, true)?)?;
        }

        for c in SpaceIsTrapSpace::read_from(annotation)? {
            self.assert_constraint(c)?;
        }

        for c in AllFixedPoints::read_from(psbn, annotation, true)? {
            self.assert_constraint(c)?;
        }

        self.assert_perturbed_annotations(psbn, annotation, true)?;

        // Z3 creates its (lexicographic) objectives in the order in which it first sees their
        // priority classes. Insert one zero-weight placeholder per class (from
        // `InferenceConstraint::soft_priority_class`), in ascending order, before every other
        // constraint.
        // TODO: This should really be done by the encoder.

        let existing_priority_classes = self
            .inference_constraints
            .iter()
            .filter_map(|(c, _)| c.soft_priority_class())
            .collect::<BTreeSet<_>>();

        for priority_class in existing_priority_classes.iter().rev() {
            let do_nothing_constraint = SoftConstraint::with_weight_and_class(
                RawConstraint::from(Bool::from_bool(true)),
                BigRational::zero(),
                *priority_class,
            );

            self.inference_constraints
                .insert(0, (Box::new(do_nothing_constraint), None));
        }

        Ok(())
    }
}
