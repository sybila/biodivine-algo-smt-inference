use crate::bn_inference::constraints::{
    ConstraintStrings, RawConstraint, RegulatorIsEssential, RegulatorIsMonotone, SoftConstraint,
    StateComparison, StateIsFixedPoint, ValueComparison,
};
use crate::bn_inference::{DynInferenceConstraint, InferenceConstraint};
use crate::smt_solver::typed_ast::{AstType, TypedAst};
use crate::smt_solver::{
    AbstractMonotoneBoundedIntOptimizeSolver, AbstractMonotoneBoundedIntSolver,
};
use biodivine_lib_param_bn::{
    BooleanNetwork, FnUpdate, ModelAnnotation, RegulatoryGraph, VariableId,
};
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Index, IndexMut};
use z3::ast::Bool;
use z3::{Sort, SortKind};

/// A single literal in a trap space specification: `0`, `1`, or `*` (any value).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SpaceLiteral {
    Zero,
    One,
    Any,
}

#[derive(Eq, PartialEq, Hash, PartialOrd, Ord, Debug, Clone)]
pub struct Space {
    name: String,
    low: String,
    high: String,
}

impl Space {
    pub fn new(name: &str) -> Space {
        let low = format!("{}__low", name);
        let high = format!("{}__high", name);
        Space {
            name: name.to_string(),
            low,
            high,
        }
    }

    pub fn low(&self) -> &str {
        &self.low
    }

    pub fn high(&self) -> &str {
        &self.high
    }

    pub fn name(&self) -> &str {
        &self.name
    }
}

/// Stores input data for a model inference problem without interacting with a solver.
pub struct InferenceProblem<SOLVER> {
    /// Collection describing the properties of variables that must appear in the inferred model.
    declared_variables: Vec<VariableData>,
    /// Collection of "named states" that can be referenced by inference constraints
    /// to assert model properties.
    declared_abstract_states: BTreeSet<String>,
    /// Collection of "named spaces" that can be referenced by inference constraints
    /// to assert model properties. Spaces are internally represented by a pair of abstract
    /// states (low and high).
    declared_abstract_spaces: BTreeMap<String, Space>,
    /// List of constraints that must be satisfied by the inferred model.
    inference_constraints: Vec<DynInferenceConstraint<SOLVER>>,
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

impl<SOLVER: 'static> Index<VariableId> for InferenceProblem<SOLVER> {
    type Output = VariableData;

    fn index(&self, index: VariableId) -> &Self::Output {
        self.get_variable(index)
            .unwrap_or_else(|| panic!("Variable `{index:?}` not found."))
    }
}

impl<SOLVER: 'static> IndexMut<VariableId> for InferenceProblem<SOLVER> {
    fn index_mut(&mut self, index: VariableId) -> &mut Self::Output {
        self.get_variable_mut(index)
            .unwrap_or_else(|| panic!("Variable `{index:?}` not found."))
    }
}

impl<SOLVER: 'static> Default for InferenceProblem<SOLVER> {
    fn default() -> Self {
        InferenceProblem::new()
    }
}

impl<SOLVER: 'static> InferenceProblem<SOLVER> {
    pub fn new() -> InferenceProblem<SOLVER> {
        InferenceProblem {
            declared_variables: vec![],
            declared_abstract_states: Default::default(),
            declared_abstract_spaces: Default::default(),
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

    pub fn get_space(&self, space_name: &str) -> Option<&Space> {
        self.declared_abstract_spaces.get(space_name)
    }

    pub fn has_state(&self, state: &str) -> bool {
        self.declared_abstract_states.contains(state)
    }

    pub fn has_space(&self, space_name: &str) -> bool {
        self.declared_abstract_spaces.contains_key(space_name)
    }

    pub fn variables(&self) -> impl Iterator<Item = VariableId> {
        (0..self.declared_variables.len()).map(VariableId::from_index)
    }

    pub fn states(&self) -> impl Iterator<Item = String> {
        self.declared_abstract_states.iter().cloned()
    }

    pub fn spaces(&self) -> impl Iterator<Item = String> {
        self.declared_abstract_spaces.keys().cloned()
    }

    pub fn constraints(&self) -> impl Iterator<Item = &dyn InferenceConstraint<SOLVER>> {
        self.inference_constraints.iter().map(|it| it.as_ref())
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

    /// Declare a new abstract space, returning true if the space was created
    /// successfully (false if it already exists).
    ///
    /// Each space is internally represented by a pair of abstract states (low and high).
    pub fn declare_space(&mut self, name: &str) -> bool {
        if self.declared_abstract_states.contains(name) {
            return false;
        }
        let space = Space::new(name);
        self.declare_state(space.low());
        self.declare_state(space.high());
        self.declared_abstract_spaces
            .insert(name.to_string(), space);
        true
    }

    /// Assert new inference constraint.
    ///
    /// Note that variables cannot be created or modified once any inference constraint
    /// has been added to this [`InferenceProblem`] instance.
    pub fn assert_constraint<C: InferenceConstraint<SOLVER>>(
        &mut self,
        constraint: C,
    ) -> Result<(), anyhow::Error> {
        constraint.validate(self)?;
        self.inference_constraints.push(Box::new(constraint));
        Ok(())
    }

    /// Assert new dynamic inference constraint.
    ///
    /// Note that variables cannot be created or modified once any inference constraint
    /// has been added to this [`InferenceProblem`] instance.
    pub fn assert_dyn_constraint(
        &mut self,
        constraint: DynInferenceConstraint<SOLVER>,
    ) -> Result<(), anyhow::Error> {
        constraint.validate(self)?;
        self.inference_constraints.push(constraint);
        Ok(())
    }
}

impl<SOLVER: AbstractMonotoneBoundedIntSolver + 'static> InferenceProblem<SOLVER> {
    /// Completely initialize the [`InferenceProblem`] from the given [`RegulatoryGraph`],
    /// declaring all variables as Boolean and using their declared regulations. All update
    /// functions are considered uninterpreted.
    pub fn from_regulatory_graph(
        rg: &RegulatoryGraph,
    ) -> Result<InferenceProblem<SOLVER>, anyhow::Error> {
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
    ) -> Result<InferenceProblem<SOLVER>, anyhow::Error> {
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

    /// Initialize monotonicity constraints. These must be encoded before trap-space
    /// specifications and any other constraints that call update functions.
    pub fn initialize_monotonicity_constraints(
        &mut self,
        rg: &RegulatoryGraph,
    ) -> Result<(), anyhow::Error> {
        for c in RegulatorIsMonotone::read_from(rg) {
            self.assert_constraint(c)?;
        }
        Ok(())
    }

    /// Initialize essentiality constraints. These call update functions and must be encoded
    /// after trap-space specifications (see [`SpaceIsTrapSpace`]).
    pub fn initialize_essentiality_constraints(
        &mut self,
        rg: &RegulatoryGraph,
    ) -> Result<(), anyhow::Error> {
        for c in RegulatorIsEssential::read_from(rg) {
            self.assert_constraint(c)?;
        }
        Ok(())
    }

    /// Initialize the regulation constraints (monotonicity and essentiality) with the assumption
    /// that all relevant regulations already exist.
    ///
    /// When trap spaces are present, call [`Self::initialize_monotonicity_constraints`],
    /// register trap constraints, then [`Self::initialize_essentiality_constraints`]
    /// to satisfy the required solver encoding order.
    pub fn initialize_regulation_constraints(
        &mut self,
        rg: &RegulatoryGraph,
    ) -> Result<(), anyhow::Error> {
        self.initialize_monotonicity_constraints(rg)?;
        self.initialize_essentiality_constraints(rg)?;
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
        // First, go through all state declarations:
        self.initialize_state_declarations(annotation)?;

        // Then go through different types of constraints, parse them, and assert them.

        for (c, _meta) in StateComparison::read_from::<SOLVER>(annotation)? {
            self.assert_constraint(c)?;
        }

        for (c, _meta) in StateIsFixedPoint::read_from::<SOLVER>(annotation)? {
            self.assert_constraint(c)?;
        }

        for (c, _meta) in ValueComparison::read_from::<SOLVER>(psbn, annotation)? {
            self.assert_constraint(c)?;
        }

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
}

impl<SOLVER: AbstractMonotoneBoundedIntOptimizeSolver + 'static> InferenceProblem<SOLVER> {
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
        // First, go through all state declarations:
        // First, go through all state declarations:
        self.initialize_state_declarations(annotation)?;

        // Then go through different types of constraints, parse them, and assert them.

        for (c, meta) in StateComparison::read_from::<SOLVER>(annotation)? {
            self.assert_dyn_constraint(SoftConstraint::wrap_if_soft(c, meta)?)?;
        }

        for (c, meta) in StateIsFixedPoint::read_from::<SOLVER>(annotation)? {
            self.assert_dyn_constraint(SoftConstraint::wrap_if_soft(c, meta)?)?;
        }

        for (c, meta) in ValueComparison::read_from::<SOLVER>(psbn, annotation)? {
            self.assert_dyn_constraint(SoftConstraint::wrap_if_soft(c, meta)?)?;
        }

        // TODO:
        //  A hack that enforces proper ordering of soft constraints.
        //  Later implementations should probably just introduce priority class
        //  as a property on all constraints and use it to introduce them in sorted order.
        //  This way, if someone wants to later do a "custom soft constraint", it may clash
        //  with this countermeasure. Also, this is something that should really be done by the
        //  encoder, assuming we ever get to some additional refactoring in there.

        let mut existing_priority_classes = BTreeSet::new();
        for c in &self.inference_constraints {
            let Some(c) = c.downcast_ref::<SoftConstraint<SOLVER>>() else {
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

            self.inference_constraints.insert(0, Box::new(do_nothing));
        }

        Ok(())
    }
}
