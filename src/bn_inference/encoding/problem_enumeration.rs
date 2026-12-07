use super::{Encoder, ProblemEncoder};
use crate::bn_inference::{
    BlockingAtom, EnumerationOptions, PerturbedElement, UpdateFunctionDefinition,
};
use crate::smt_solver::extensions::projection_enumeration::{
    ProjectionEnumeration, ProjectionTerm,
};
use biodivine_lib_param_bn::VariableId;
use std::collections::BTreeSet;

impl ProblemEncoder {
    /// Build a [`ProjectionEnumeration`] that will enumerate solutions which differ in
    /// the values of the given [`BlockingAtom`] projection.
    ///
    /// # Errors
    ///
    /// Fails if some blocking atom is not valid in this problem.
    pub(crate) fn mk_projection_enumeration(
        &self,
        options: &EnumerationOptions,
    ) -> Result<ProjectionEnumeration, anyhow::Error> {
        for atom in &options.projection {
            atom.validate(&self.problem)?;
        }

        // Some atoms can "overlap" (e.g., `*/*` and `x/*`). The repeated terms are harmless,
        // because the blocking clause keeps each disjunct once.
        let mut terms = Vec::new();
        for atom in BTreeSet::from_iter(&options.projection) {
            match atom {
                BlockingAtom::AllStates => {
                    for state in self.problem.non_space_states() {
                        self.push_state_terms(&mut terms, &state);
                    }
                }
                BlockingAtom::State(state) => self.push_state_terms(&mut terms, state),
                BlockingAtom::Variable(var_name) => {
                    let variable = self.get_variable(var_name);
                    for state in self.problem.non_space_states() {
                        terms.push(self.mk_state_term(&state, variable));
                    }
                }
                BlockingAtom::VariableInState(state, var_name) => {
                    terms.push(self.mk_state_term(state, self.get_variable(var_name)));
                }
                BlockingAtom::AllSpaces => {
                    for space in self.problem.spaces() {
                        for variable in self.problem.variables() {
                            self.push_space_terms(&mut terms, &space, variable);
                        }
                    }
                }
                BlockingAtom::Space(space) => {
                    for variable in self.problem.variables() {
                        self.push_space_terms(&mut terms, space, variable);
                    }
                }
                BlockingAtom::SpaceVariable(var_name) => {
                    let variable = self.get_variable(var_name);
                    for space in self.problem.spaces() {
                        self.push_space_terms(&mut terms, &space, variable);
                    }
                }
                BlockingAtom::VariableInSpace(space, var_name) => {
                    self.push_space_terms(&mut terms, space, self.get_variable(var_name));
                }
                BlockingAtom::AllFunctions => {
                    for variable in self.problem.variables() {
                        terms.extend(self.mk_function_term(variable));
                    }
                }
                BlockingAtom::FunctionPoints(var_name) => {
                    terms.extend(self.mk_function_term(self.get_variable(var_name)));
                }
                BlockingAtom::MaximalSoftConstraints => {
                    terms.push(ProjectionTerm::MaximalSoftConstraints);
                }
                BlockingAtom::AllPerturbations => {
                    for perturbation in self.problem.perturbations() {
                        self.push_perturbation_terms(&mut terms, &perturbation);
                    }
                }
                BlockingAtom::Perturbation(perturbation) => {
                    self.push_perturbation_terms(&mut terms, perturbation);
                }
                BlockingAtom::PerturbationVariable(perturbation, var_name) => {
                    let element = PerturbedElement::Variable(self.get_variable(var_name));
                    terms.extend(self.mk_perturbation_term(perturbation, element));
                }
                BlockingAtom::PerturbationRegulation(perturbation, regulator, target) => {
                    let element = PerturbedElement::Regulation {
                        regulator: self.get_variable(regulator),
                        target: self.get_variable(target),
                    };
                    terms.extend(self.mk_perturbation_term(perturbation, element));
                }
            }
        }

        Ok(ProjectionEnumeration::new(terms, options.max_solutions)
            .with_fn_point_blocking_strategy(options.point_blocking_strategy)
            .with_optimal_only(options.optimal_only))
    }

    /// The value of the given variable in the given state.
    fn mk_state_term(&self, state: &str, variable: VariableId) -> ProjectionTerm {
        ProjectionTerm::Value(self.state_atom(state, variable).clone())
    }

    /// The values of all variables in the given state.
    fn push_state_terms(&self, terms: &mut Vec<ProjectionTerm>, state: &str) {
        for variable in self.problem.variables() {
            terms.push(self.mk_state_term(state, variable));
        }
    }

    /// The value (`0` = `[0, 0]`, `1` = `[1, 1]`, `*` = `[0, 1]`) of the given variable in
    /// the given space: the values of both bounds (a space is never empty, so the bounds determine
    /// the value uniquely).
    fn push_space_terms(&self, terms: &mut Vec<ProjectionTerm>, space: &str, variable: VariableId) {
        let space = self
            .problem
            .get_space(space)
            .expect("Correctness violation: Space does not exist.");
        terms.push(self.mk_state_term(space.low(), variable));
        terms.push(self.mk_state_term(space.high(), variable));
    }

    /// The point-based partial specification of the update function of the given variable.
    /// A fully specified function has no other options to explore, so it has no term.
    fn mk_function_term(&self, variable: VariableId) -> Option<ProjectionTerm> {
        // `FuncDecl` cannot be cloned, but the declaration of an update function is
        // deterministic, so we can rebuild an equivalent one.
        match UpdateFunctionDefinition::from_variable_data(&self.problem, variable) {
            UpdateFunctionDefinition::Uninterpreted(declaration) => {
                Some(ProjectionTerm::FunctionPoints(declaration))
            }
            UpdateFunctionDefinition::FullySpecified(_) => None,
        }
    }

    /// How `perturbation` perturbs the given `element`: for a candidate, whether it is applied,
    /// and if so, its inferred value. A fixed value that must be perturbed has no term.
    fn mk_perturbation_term(
        &self,
        perturbation: &str,
        element: PerturbedElement,
    ) -> Option<ProjectionTerm> {
        let value = self.perturbation_value_atom(perturbation, element).cloned();
        match self.perturbation_selector_symbol(perturbation, element) {
            Some(selector) => Some(ProjectionTerm::Guarded {
                selector: selector.clone(),
                value,
            }),
            None => value.map(ProjectionTerm::Value),
        }
    }

    /// How `perturbation` perturbs each of its elements.
    fn push_perturbation_terms(&self, terms: &mut Vec<ProjectionTerm>, perturbation: &str) {
        let entries = self
            .problem
            .get_perturbation(perturbation)
            .expect("Correctness violation: Perturbation does not exist.");
        for element in entries.keys() {
            terms.extend(self.mk_perturbation_term(perturbation, *element));
        }
    }

    /// Retrieve a [`VariableId`] of a variable name that already passed validation.
    fn get_variable(&self, name: &str) -> VariableId {
        self.problem
            .find_variable(name)
            .expect("Correctness violation: Variable does not exist.")
    }
}
