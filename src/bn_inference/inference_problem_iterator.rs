use crate::bn_inference::UpdateFunctionDefinition;
use crate::bn_inference::constraints::check_perturbation_exists;
use crate::bn_inference::constraints::check_state_exists;
use crate::bn_inference::constraints::check_variable_name_exists;
use crate::bn_inference::{Encoder, InferenceProblem, PerturbedElement, ProblemEncoder};
use crate::smt_solver::Solver;
use crate::smt_solver::utils::{TypedAst, extract_specific_function_applications};
use anyhow::anyhow;
use biodivine_lib_param_bn::VariableId;
use linked_hash_set::LinkedHashSet;
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;
use std::sync::LazyLock;
use z3::ast::Bool;
use z3::{FuncDecl, Model};

/// Matches `$name` to identify functions.
static RE_DOLLAR_NAME: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^\$([a-zA-Z_][a-zA-Z0-9_]*)$").unwrap());

/// Matches `name/name`, `*/name`, `name/*`, and `*/*` to identify `state/variable` combinations.
static RE_NAME_SLASH_NAME: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^([a-zA-Z_][a-zA-Z0-9_]*|\*)/([a-zA-Z_][a-zA-Z0-9_]*|\*)$").unwrap()
});

/// Matches `@name/name->name` to identify a `perturbation/regulator->target` combination.
static RE_AT_NAME_SLASH_REGULATION: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^@([a-zA-Z_][a-zA-Z0-9_]*)/([a-zA-Z_][a-zA-Z0-9_]*)->([a-zA-Z_][a-zA-Z0-9_]*)$")
        .unwrap()
});

/// Matches `@name/name`, `@name/*`, and `@*/*` to identify `perturbation/variable` combinations.
static RE_AT_NAME_SLASH_NAME: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"^@([a-zA-Z_][a-zA-Z0-9_]*|\*)/([a-zA-Z_][a-zA-Z0-9_]*|\*)$").unwrap()
});

/// Represents a single "object" that can be blocked during solution enumeration. When multiple
/// blocking atoms are defined, the enumerated solutions must differ in at least one atom.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum BlockingAtom {
    /// Blocks all variables valuations across all states (represented as `*/*`).
    AllStates,

    /// Block all variable valuations in the given state (represented as `state/*`).
    State(String),

    /// Block the valuations of the given variable across all states (represented as `*/variable`).
    Variable(String),

    /// Block the valuation of a single variable in a given state (represented as `state/variable`).
    VariableInState(String, String),

    /// Block all update functions using (represented as `$*`).
    AllFunctions,

    /// Block the partial specification of an update function given by the points that
    /// appear in the inference constraints (represented as `$variable`).
    ///
    /// Note (1): This does not actually enumerate *all* admissible update functions, only those
    /// that are "observably different" in the context of the SMT query. To enumerate all
    /// functions, we need to also enumerate all functions admissible under the point-wise
    /// partial function specification.
    ///
    /// Note (2): If the function is fully specified, this should not generate any additional
    /// constraints and will simply repeat the same result until other options for the remaining
    /// blocking atoms are exhausted.
    FunctionPoints(String),

    /// Block the perturbed elements (variables and regulations) of all perturbations
    /// (represented as `@*/*`).
    AllPerturbations,

    /// Block the perturbed elements (variables and regulations) of one perturbation
    /// (represented as `@perturbation/*`).
    Perturbation(String),

    /// Block how a perturbation perturbs one variable (represented as `@perturbation/variable`).
    ///
    /// For a candidate, this blocks whether it is perturbed, and its inferred value only when it
    /// is perturbed. A fixed value that must be perturbed is never blocked.
    PerturbationVariable(String, String),

    /// Block how a perturbation perturbs one regulation
    /// (represented as `@perturbation/regulator->target`). Same rules as
    /// [`BlockingAtom::PerturbationVariable`].
    PerturbationRegulation(String, String, String),
}

impl BlockingAtom {
    /// Check that the blocking atom can be safely applied in the given [`InferenceProblem`].
    pub fn validate(&self, problem: &InferenceProblem) -> Result<(), anyhow::Error> {
        match self {
            BlockingAtom::State(state_name) => check_state_exists(problem, state_name),
            BlockingAtom::Variable(var_name) | BlockingAtom::FunctionPoints(var_name) => {
                check_variable_name_exists(problem, var_name)?;
                Ok(())
            }
            BlockingAtom::VariableInState(state_name, var_name) => {
                check_state_exists(problem, state_name)?;
                check_variable_name_exists(problem, var_name)?;
                Ok(())
            }
            BlockingAtom::Perturbation(perturbation) => {
                check_perturbation_exists(problem, perturbation)
            }
            BlockingAtom::PerturbationVariable(perturbation, var_name) => {
                check_perturbation_exists(problem, perturbation)?;
                check_variable_name_exists(problem, var_name)?;
                let listed = problem
                    .find_variable(var_name)
                    .zip(problem.get_perturbation(perturbation))
                    .is_some_and(|(var, entries)| {
                        entries.contains_key(&PerturbedElement::Variable(var))
                    });
                if !listed {
                    anyhow::bail!(
                        "Variable `{var_name}` is not listed under perturbation `{perturbation}`."
                    );
                }
                Ok(())
            }
            BlockingAtom::PerturbationRegulation(perturbation, regulator, target) => {
                check_perturbation_exists(problem, perturbation)?;
                check_variable_name_exists(problem, regulator)?;
                check_variable_name_exists(problem, target)?;
                let listed = problem
                    .find_variable(regulator)
                    .zip(problem.find_variable(target))
                    .zip(problem.get_perturbation(perturbation))
                    .is_some_and(|((regulator, target), entries)| {
                        entries.contains_key(&PerturbedElement::Regulation { regulator, target })
                    });
                if !listed {
                    anyhow::bail!(
                        "Regulation `{regulator} -> {target}` is not listed under perturbation `{perturbation}`."
                    );
                }
                Ok(())
            }
            BlockingAtom::AllStates
            | BlockingAtom::AllFunctions
            | BlockingAtom::AllPerturbations => Ok(()),
        }
    }
}

impl FromStr for BlockingAtom {
    type Err = anyhow::Error;

    fn from_str(input: &str) -> Result<Self, Self::Err> {
        if input == "$*" {
            Ok(BlockingAtom::AllFunctions)
        } else if let Some(caps) = RE_DOLLAR_NAME.captures(input) {
            Ok(BlockingAtom::FunctionPoints(caps[1].to_string()))
        } else if let Some(caps) = RE_AT_NAME_SLASH_REGULATION.captures(input) {
            Ok(BlockingAtom::PerturbationRegulation(
                caps[1].to_string(),
                caps[2].to_string(),
                caps[3].to_string(),
            ))
        } else if let Some(caps) = RE_AT_NAME_SLASH_NAME.captures(input) {
            let perturbation = caps[1].to_string();
            let var_name = caps[2].to_string();
            match (perturbation.as_str(), var_name.as_str()) {
                ("*", "*") => Ok(BlockingAtom::AllPerturbations),
                ("*", _) => Err(anyhow!(
                    "Input `{input}` is not supported; use `@perturbation/{var_name}` or `@*/*`"
                )),
                (_, "*") => Ok(BlockingAtom::Perturbation(perturbation)),
                (_, _) => Ok(BlockingAtom::PerturbationVariable(perturbation, var_name)),
            }
        } else if let Some(caps) = RE_NAME_SLASH_NAME.captures(input) {
            let state_name = caps[1].to_string();
            let var_name = caps[2].to_string();
            match (state_name.as_str(), var_name.as_str()) {
                ("*", "*") => Ok(BlockingAtom::AllStates),
                ("*", _) => Ok(BlockingAtom::Variable(var_name)),
                (_, "*") => Ok(BlockingAtom::State(state_name)),
                (_, _) => Ok(BlockingAtom::VariableInState(state_name, var_name)),
            }
        } else {
            Err(anyhow!(
                "Input `{input}` is not an update function (`$name`), a state expression (`state/variable`), or a perturbation expression (`@perturbation/variable` or `@perturbation/regulator->target`)"
            ))
        }
    }
}

/// Iterates through [`Model`] instances generated by an SMT solver such that each [`Model`]
/// represents a unique combination of values across given "blocking atoms".
///
/// These "blocking atoms" can correspond to state variables or point-wise update function
/// definitions (see [`BlockingAtom`]). The iterator also needs a reference to
/// [`ProblemEncoder`] in order to generate blocking clauses from
/// individual [`BlockingAtom`] instances.
///
/// Note that the solver is permanently modified as additional blocking clauses are added
/// throughout iteration. Some solvers support "scopes" via `push` and `pop` commands.
/// These can be used to restore the solver state after iteration is complete, but this is
/// up to the user of [`InferenceProblemIterator`] to implement.
///
pub struct InferenceProblemIterator<'a> {
    encoder: &'a ProblemEncoder,
    solver: Solver,
    // Note: Some atoms can "overlap" (e.g., `*/*` and `x/*`). This introduces some repetition
    // into individual blocking clauses, but is ultimately harmless in terms of correctness.
    blocking_atoms: BTreeSet<BlockingAtom>,
    // Precomputed map of all unique function applications. This is used for blocking
    // functions (no need to search through all assertions on every iteration).
    //
    // TODO: These are syntactic occurrences, not points the current model depends on.
    //       Blocking them can enumerate completions that differ only at unused inputs: dead
    //       `ite` branches of candidate perturbations, unused state/perturbation atoms,
    //       unsatisfied soft constraints, and applications that appear only in extension
    //       lemmas or bounds. Folding known Booleans (candidate selectors) and simplifying —
    //       as `fix_candidate_selectors` did — drops some dead `ite` branches but does not
    //       fix the general relevance problem. See also the TODO on `ProblemEncoder::state_atoms`.
    // TODO: These are collected before the solver is constructed, so they do not depend on
    //       the solver's current state. This may be a problem if solver creates additional
    //       constraints during iteration involving new function applications.
    unique_fn_applications: BTreeMap<VariableId, LinkedHashSet<TypedAst>>,
}

impl<'a> InferenceProblemIterator<'a> {
    pub fn new(
        encoder: &'a ProblemEncoder,
        solver: Solver,
        blocking_atoms: &[BlockingAtom],
    ) -> Result<Self, anyhow::Error> {
        // Check that all blocking atoms are valid.
        for atom in blocking_atoms {
            atom.validate(&encoder.problem)?;
        }

        // Collect metadata for function applications.
        let mut fn_applications = BTreeMap::new();
        for atom in blocking_atoms {
            if let BlockingAtom::FunctionPoints(var_name) = atom {
                let var_id = encoder
                    .problem
                    .find_variable(var_name)
                    .expect("Correctness violation: Variable does not exist.");
                if let UpdateFunctionDefinition::Uninterpreted(declaration) =
                    encoder.update_function(var_id)
                {
                    // Only uninterpreted functions need to be processed this way. Fully specified
                    // functions do not need to be blocked.
                    fn_applications.insert(
                        var_id,
                        collect_applications(solver.enforced_constraints(), declaration),
                    );
                }
            }

            if *atom == BlockingAtom::AllFunctions {
                for var_id in encoder.problem.variables() {
                    if let UpdateFunctionDefinition::Uninterpreted(declaration) =
                        encoder.update_function(var_id)
                    {
                        fn_applications.insert(
                            var_id,
                            collect_applications(solver.enforced_constraints(), declaration),
                        );
                    }
                }
            }
        }

        Ok(InferenceProblemIterator {
            encoder,
            solver,
            blocking_atoms: BTreeSet::from_iter(blocking_atoms.iter().cloned()),
            unique_fn_applications: fn_applications,
        })
    }

    pub fn solver(&self) -> &Solver {
        &self.solver
    }

    pub fn into_solver(self) -> Solver {
        self.solver
    }

    /// Generate a [`Bool`] formula that is true in every model that shares the value of
    /// the given variable in the given state with the current [`Model`].
    fn block_state_variable_atom(&self, model: &Model, state: &str, variable: VariableId) -> Bool {
        let atom_ast = self.encoder.state_atom(state, variable);
        let atom_eval = atom_ast
            .eval_as_constant(model)
            .expect("Correctness violation: Cannot evaluate state value.");
        atom_ast
            .eq(&atom_ast.ast_type().new_value(atom_eval))
            .expect("Correctness violation: Atom and its evaluation are incomparable.")
    }

    /// Generate a [`Bool`] formula that is true in every model that shares the valuation
    /// of the given state with the given [`Model`].
    fn block_state_atoms(&self, model: &Model, state: &str) -> Bool {
        let args = self
            .encoder
            .problem
            .variables()
            .map(|var| self.block_state_variable_atom(model, state, var))
            .collect::<Vec<_>>();
        Bool::and(&args)
    }

    /// Generate a [`Bool`] formula that is true in every model that shares the valuation
    /// of a variable across all states with the given [`Model`].
    fn block_variable_atoms(&self, model: &Model, variable: VariableId) -> Bool {
        let args = self
            .encoder
            .problem
            .states()
            .map(|state| self.block_state_variable_atom(model, &state, variable))
            .collect::<Vec<_>>();
        Bool::and(&args)
    }

    /// Generate a [`Bool`] formula that is true in every model that shares the valuation
    /// of all states (across all variables) with the given [`Model`].
    fn block_all_state_atoms(&self, model: &Model) -> Bool {
        let args = self
            .encoder
            .problem
            .states()
            .map(|state| self.block_state_atoms(model, &state))
            .collect::<Vec<_>>();
        Bool::and(&args)
    }

    /// Generate a [`Bool`] formula that is true in every model that shares the same
    /// point-based partial specification of all update functions.
    fn block_all_functions(
        &self,
        model: &Model,
        applications: &BTreeMap<VariableId, LinkedHashSet<TypedAst>>,
    ) -> Bool {
        let args = self
            .encoder
            .problem
            .variables()
            .map(|var| self.block_function_points(model, var, applications))
            .collect::<Vec<_>>();
        Bool::and(&args)
    }

    /// Generate a [`Bool`] formula that is true in every model that shares the same
    /// point-based partial specification of the update function corresponding
    /// to the given variable.
    fn block_function_points(
        &self,
        model: &Model,
        variable: VariableId,
        applications: &BTreeMap<VariableId, LinkedHashSet<TypedAst>>,
    ) -> Bool {
        if let UpdateFunctionDefinition::Uninterpreted(_) = self.encoder.update_function(variable) {
            let points = applications
                .get(&variable)
                .expect("Correctness violation: Function points not found.");

            // Evaluate the function across all relevant points, but only keep unique values:
            let points: LinkedHashSet<(Vec<TypedAst>, TypedAst)> = points
                .iter()
                .map(|app| {
                    let args = app
                        .typed_children()
                        .expect("Correctness violation: Argument types invalid.")
                        .into_iter()
                        .map(|arg| {
                            arg.eval_in(model)
                                .expect("Correctness violation: Argument cannot be evaluated.")
                        })
                        .collect::<Vec<_>>();
                    let output = app
                        .eval_in(model)
                        .expect("Correctness violation: Function call cannot be evaluated.");
                    (args, output)
                })
                .collect::<LinkedHashSet<_>>();

            // Build an assertion for each unique point in the set:
            let point_assertions = points
                .into_iter()
                .map(|(args, output)| {
                    let application = self.encoder.mk_update_function_call(variable, &args);
                    application.eq(&output).expect(
                        "Correctness violation: Function output and application incompatible.",
                    )
                })
                .collect::<Vec<_>>();

            Bool::and(&point_assertions)
        } else {
            // A fully specified function cannot be blocked, because there are no
            // other solutions to explore (all other models will share this solution).
            Bool::from_bool(true)
        }
    }

    /// Generate a [`Bool`] formula that is true in every model that shares the perturbation of
    /// `element` in `perturbation` with the given [`Model`].
    ///
    /// For a candidate perturbation, this is whether it is perturbed and, only if it is, its value.
    /// A fixed value that must be perturbed produces `true`.
    fn block_perturbation_value(
        &self,
        model: &Model,
        perturbation: &str,
        element: PerturbedElement,
    ) -> Bool {
        let mut clause = Vec::new();
        if let Some(selector) = self
            .encoder
            .perturbation_selector_symbol(perturbation, element)
        {
            let perturbed = model
                .eval(selector, true)
                .and_then(|it| it.as_bool())
                .expect("Correctness violation: Cannot evaluate perturbation selector.");
            if !perturbed {
                // The value of an unperturbed candidate does not matter.
                return selector.not();
            }
            clause.push(selector.clone());
        }
        if let Some(atom) = self.encoder.perturbation_value_atom(perturbation, element) {
            let value = atom
                .eval_as_constant(model)
                .expect("Correctness violation: Cannot evaluate perturbation atom.");
            clause.push(
                atom.eq(&atom.ast_type().new_value(value))
                    .expect("Correctness violation: Atom and its evaluation are incomparable."),
            );
        }
        Bool::and(&clause)
    }

    /// Generate a [`Bool`] formula that is true in every model that shares the perturbation of
    /// all elements of `perturbation` with the given [`Model`].
    fn block_perturbation(&self, model: &Model, perturbation: &str) -> Bool {
        let entries = self
            .encoder
            .problem
            .get_perturbation(perturbation)
            .expect("Correctness violation: Perturbation does not exist.");
        let args = entries
            .keys()
            .map(|element| self.block_perturbation_value(model, perturbation, *element))
            .collect::<Vec<_>>();
        Bool::and(&args)
    }

    /// Generate a [`Bool`] formula that is true in every model that shares all inferred
    /// values of all perturbations with the given [`Model`].
    fn block_all_perturbations(&self, model: &Model) -> Bool {
        let args = self
            .encoder
            .problem
            .perturbations()
            .map(|perturbation| self.block_perturbation(model, &perturbation))
            .collect::<Vec<_>>();
        Bool::and(&args)
    }

    /// A utility function that retrieves a [`VariableId`] based on a given variable name.
    /// The function panics if the name does not exist. Generally, this method should be called
    /// only once validation has passed and the names are guaranteed to represent valid variables.
    fn get_variable(&self, name: &str) -> VariableId {
        self.encoder
            .problem
            .find_variable(name)
            .expect("Correctness violation: Variable does not exist.")
    }
}

impl<'a> Iterator for InferenceProblemIterator<'a> {
    type Item = Result<Model, anyhow::Error>;

    fn next(&mut self) -> Option<Self::Item> {
        let model = match self.solver.check() {
            Ok(Some(model)) => model,
            Ok(None) => return None,
            Err(error) => return Some(Err(error)),
        };

        let applications = &self.unique_fn_applications;
        let mut blocking_clauses = Vec::new();

        for block in &self.blocking_atoms {
            let clause = match block {
                BlockingAtom::AllStates => self.block_all_state_atoms(&model),
                BlockingAtom::AllFunctions => self.block_all_functions(&model, applications),
                BlockingAtom::State(state_name) => self.block_state_atoms(&model, state_name),
                BlockingAtom::Variable(var_name) => {
                    self.block_variable_atoms(&model, self.get_variable(var_name))
                }
                BlockingAtom::VariableInState(state_name, var_name) => {
                    self.block_state_variable_atom(&model, state_name, self.get_variable(var_name))
                }
                BlockingAtom::FunctionPoints(var_name) => {
                    self.block_function_points(&model, self.get_variable(var_name), applications)
                }
                BlockingAtom::AllPerturbations => self.block_all_perturbations(&model),
                BlockingAtom::Perturbation(perturbation) => {
                    self.block_perturbation(&model, perturbation)
                }
                BlockingAtom::PerturbationVariable(perturbation, var_name) => {
                    let element = PerturbedElement::Variable(self.get_variable(var_name));
                    self.block_perturbation_value(&model, perturbation, element)
                }
                BlockingAtom::PerturbationRegulation(perturbation, regulator, target) => {
                    let element = PerturbedElement::Regulation {
                        regulator: self.get_variable(regulator),
                        target: self.get_variable(target),
                    };
                    self.block_perturbation_value(&model, perturbation, element)
                }
            };
            blocking_clauses.push(clause);
        }

        // Describes the exact values of blocked elements in the current `model`.
        let blocking_formula = Bool::and(&blocking_clauses);
        // Prevents future models from having the same values.
        if let Err(error) = self.solver.assert(&blocking_formula.not()) {
            return Some(Err(error));
        }

        Some(Ok(model))
    }
}

/// Unique applications of `declaration` in `assertions`.
fn collect_applications<'a>(
    assertions: impl IntoIterator<Item = &'a Bool>,
    declaration: &FuncDecl,
) -> LinkedHashSet<TypedAst> {
    let mut applications = LinkedHashSet::new();
    for assertion in assertions {
        applications.extend(
            extract_specific_function_applications(assertion, declaration)
                .into_iter()
                .map(|it| {
                    TypedAst::try_from(it)
                        .expect("Correctness violation: Function has invalid type.")
                }),
        );
    }
    applications
}
