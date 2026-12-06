use biodivine_algo_smt_inference::bn_inference::constraints::{
    SpaceBinding, SpaceIsNonEmpty, SpaceIsTrapSpace, StateIsFixedPoint, ValueComparison,
};
use biodivine_algo_smt_inference::bn_inference::{
    BlockingAtom, InferenceProblem, InferenceProblemEncoder, InferenceProblemIterator, SpaceLiteral,
};
use biodivine_algo_smt_inference::smt_solver::{
    AbstractMonotoneSolver, AbstractSolver, BoundedIntSolver, DynMonotoneBoundedIntSolver,
    InstantiatedMonotoneSolver, LAZY_EXPORT_ERROR, QuantifiedMonotoneSolver,
};
use biodivine_lib_param_bn::{BooleanNetwork, ModelAnnotation};
use clap::Parser;
use clap::builder::PossibleValuesParser;
use log::{error, info};
use std::collections::BTreeMap;
use std::str::FromStr;
use z3::{Model, SatResult, set_global_param};

/// The SMT-LIB logic of an exported query (`--dump-smt2`): uninterpreted functions,
/// quantifiers, and linear integer arithmetic. Z3 writes no `set-logic` itself.
const SMT2_LOGIC: &str = "UFLIA";

#[derive(Parser)]
#[clap(about = "SMT benchmarking prototype for BN inference.")]
struct Arguments {
    /// Path to an AEON file with a PSBN model and fixed point annotations.
    model_path: String,

    /// If specified, a satisfying BN is saved to this file (only supported for Boolean
    /// inference problems!). When enumerating, solution index is appended before
    /// the file extension (e.g., `.2.aeon`).
    #[clap(short, long)]
    output_path: Option<String>,

    /// If specified, inferred state valuations are saved to this CSV file. The first column
    /// is the state name, followed by one column per variable. When enumerating, solution
    /// index is appended before the file extension (e.g., `.2.csv`).
    #[clap(long)]
    states_output_path: Option<String>,

    /// Used SMT monotonicity encoding type.
    #[clap(long, value_parser = PossibleValuesParser::new(["instantiated-eager", "instantiated-lazy", "quantified-individual", "quantified-merge"]), default_value = "instantiated-eager")]
    solver: String,

    /// Automatically eliminates some simple Boolean universal quantifiers.
    #[clap(long, default_value = "true")]
    boolean_quantifier_optimization: Option<bool>,

    /// When lazy instantiation is enabled, this option enforces that a fresh solver is used
    /// for every iteration. This is typically *worse* than reusing an existing solver (hence
    /// the option is off by default). However, in rare cases it can be helpful to reset
    /// the solver state between iterations.
    ///
    /// For other solvers, the option is ignored.
    #[clap(long, default_value = "false")]
    force_lazy_reinitialization: Option<bool>,

    /// When lazy instantiation is enabled, this option enforces that specification consistency
    /// lemmas are only applied once monotonicity and specification search converged.
    /// Currently enabled by default.
    #[clap(long, default_value = "true")]
    defer_lazy_consistency_lemmas: Option<bool>,

    /// Automatically propagates exact state observations, simplifying the SMT query
    #[clap(long, default_value = "true")]
    propagate_observations: Option<bool>,

    /// If set, the solver is informed which variables correspond to subspace encodings and is
    /// told to prefer "any" (i.e. "*") values for these variables. This is purely a heuristic
    /// and does not guarantee any additional properties of the solutions.
    #[clap(long, default_value = "true")]
    bias_subspaces_to_any: Option<bool>,

    /// If set to `true`, the solver will print the inferred update functions for all variables.
    #[clap(long, default_value = "false")]
    print_update_rules: bool,

    /// If set to `true`, the solver will also print the inferred state valuations.
    #[clap(long, default_value = "false")]
    print_state_valuations: bool,

    /// Log level verbosity. Flag `-v` sets log level to 'info'. Manually, you can specify: 'trace', 'debug', 'info', 'warn', or 'error'.
    /// Settings 'info', 'debug' and 'trace' also enable verbose logging within Z3.
    #[arg(long, short, num_args = 0..=1, default_missing_value = "info", require_equals = true)]
    verbose: Option<String>,

    /// The number of solutions to enumerate. May not include all unique solutions (for functions
    /// equivalent w.r.t. inference constraints, only one representative example is listed).
    ///
    /// If zero, only 0/1/? is printed to indicate UNSAT/SAT/INTERRUPTED.
    #[clap(long = "solutions", default_value_t = 1)]
    solutions: usize,

    /// Blocking atoms used for solution projection during enumeration (e.g. `*/*` = all state data,
    /// `state/*` = all data in one state, `*/var` = all variable data across states,
    /// `state/var` = variable in state, `$var` = function of var).
    #[clap(long, value_parser = parse_blocking_atom, default_values = ["*/*", "$*"])]
    projection: Vec<BlockingAtom>,

    /// If specified, the SMT query is written to this file in the SMT-LIB format instead of
    /// being solved. Supported by `instantiated-eager` and the quantified strategies, not by
    /// `instantiated-lazy` (its query is only built iteratively). The query does not include
    /// the subspace bias. Cannot be combined with options for solving or printing results.
    /// The query sets the logic `UFLIA` (see [`SMT2_LOGIC`]).
    ///
    /// The `instantiated-eager` solver dump contains all instantiation lemmas and can be much
    /// larger than a quantified one.
    #[clap(long, conflicts_with_all = [
        "solutions",
        "projection",
        "output_path",
        "states_output_path",
        "print_update_rules",
        "print_state_valuations",
        "force_lazy_reinitialization",
        "defer_lazy_consistency_lemmas",
        "bias_subspaces_to_any",
    ])]
    dump_smt2: Option<String>,
}

/// A non-empty set of allowed literals for one variable in a trap space (e.g. `[1, "*"]`).
/// Single literals in JSON are parsed as singleton vectors.
type SpaceValue = Vec<SpaceLiteral>;

fn parse_trap_literal(value: &serde_json::Value) -> Result<SpaceLiteral, String> {
    match value {
        serde_json::Value::Number(number) => match number.as_u64() {
            Some(0) => Ok(SpaceLiteral::Zero),
            Some(1) => Ok(SpaceLiteral::One),
            _ => Err(format!("Invalid trap literal number: {number}")),
        },
        serde_json::Value::String(string) => match string.as_str() {
            "0" => Ok(SpaceLiteral::Zero),
            "1" => Ok(SpaceLiteral::One),
            "*" => Ok(SpaceLiteral::Any),
            _ => Err(format!("Invalid trap literal string: {string}")),
        },
        other => Err(format!("Invalid trap literal: {other}")),
    }
}

fn parse_trap_value(value: serde_json::Value) -> Result<SpaceValue, String> {
    match value {
        serde_json::Value::Array(values) => {
            if values.is_empty() {
                return Err("Trap value set must be non-empty".to_string());
            }
            values.iter().map(parse_trap_literal).collect()
        }
        other => parse_trap_literal(&other).map(|literal| vec![literal]),
    }
}

fn parse_trap_space(json_str: &str) -> BTreeMap<String, SpaceValue> {
    let raw: BTreeMap<String, serde_json::Value> =
        serde_json::from_str(json_str).expect("Failed to parse trap space string as JSON");
    raw.into_iter()
        .map(|(var_name, value)| {
            let trap_value = parse_trap_value(value).unwrap_or_else(|err| {
                panic!("Invalid trap value for variable `{var_name}`: {err}")
            });
            (var_name, trap_value)
        })
        .collect()
}

fn parse_blocking_atom(input: &str) -> Result<BlockingAtom, String> {
    BlockingAtom::from_str(input).map_err(|err| err.to_string())
}

fn indexed_output_path(path: &str, solution_index: usize, extension: &str) -> String {
    if solution_index > 0 {
        path.replace(extension, &format!("{solution_index}{extension}"))
    } else {
        path.to_string()
    }
}

fn write_states_csv<S: AbstractSolver + 'static>(
    encoder: &InferenceProblemEncoder<S>,
    model: &Model,
    psbn: &BooleanNetwork,
    output_path: &str,
) -> Result<(), anyhow::Error> {
    let mut variables: Vec<_> = psbn.variables().collect();
    variables.sort_by_key(|var| psbn.get_variable_name(*var));

    let variable_names = variables
        .iter()
        .map(|var| psbn.get_variable_name(*var).to_string())
        .collect::<Vec<_>>();

    let mut lines = vec![format!("ID, {}", variable_names.join(", "))];

    for state in encoder.problem.states() {
        let decoded = encoder.decode_state(&state, model);
        let values = variables
            .iter()
            .map(|var| {
                decoded
                    .get(var)
                    .copied()
                    .expect("Correctness violation: missing state variable valuation.")
                    .to_string()
            })
            .collect::<Vec<_>>();
        lines.push(format!("{state}, {}", values.join(", ")));
    }

    std::fs::write(output_path, format!("{}\n", lines.join("\n")))?;
    Ok(())
}

fn print_solution_details<S: AbstractMonotoneSolver + 'static>(
    encoder: &InferenceProblemEncoder<S>,
    solver: &S,
    model: &Model,
    psbn: &BooleanNetwork,
    args: &Arguments,
    solution_index: usize,
) -> Result<(), anyhow::Error> {
    if solution_index > 0 {
        // Only print the header if enumerating multiple solutions.
        println!("=== Solution #{solution_index} ===");
    }
    if let Some(output_path) = &args.output_path {
        let output_path = indexed_output_path(output_path, solution_index, ".aeon");
        info!("Exporting inferred Boolean network to {output_path}...");

        match encoder.decode_boolean_network(solver, model, true) {
            Ok(bn) => {
                std::fs::write(&output_path, bn.to_string())?;
                info!("Inferred Boolean network exported to {output_path}.");
            }
            Err(err) => {
                error!("Unable to decode Boolean network. {err}",);
            }
        }
    }

    if let Some(output_path) = &args.states_output_path {
        let output_path = indexed_output_path(output_path, solution_index, ".csv");
        info!("Exporting inferred state valuations to {output_path}...");
        write_states_csv(encoder, model, psbn, &output_path)?;
        info!("Inferred state valuations exported to {output_path}.");
    }

    if args.print_state_valuations {
        println!("=== State table ===");
        for state in encoder.problem.states() {
            let decoded = encoder.decode_state(&state, model);
            let named = decoded
                .into_iter()
                .map(|(a, b)| (psbn.get_variable_name(a), b))
                .collect::<BTreeMap<_, _>>();
            println!("State `{state}`: {:?}", named);
        }
    }

    if args.print_update_rules {
        for var in psbn.variables() {
            let function = encoder.decode_update_function(var, solver, model)?;
            println!("=== Function table {} ===", psbn.get_variable_name(var));
            println!("{}", function);
        }
    }

    Ok(())
}

fn main() -> Result<(), anyhow::Error> {
    let args = Arguments::parse();

    // Handle verbose logging - if specified, override env_logger settings.
    // Otherwise, adhere to settings read from `RUST_LOG`.
    if let Some(ref log_level_str) = args.verbose {
        let filter = match log_level_str.as_str() {
            "trace" => log::LevelFilter::Trace,
            "debug" => log::LevelFilter::Debug,
            "info" => log::LevelFilter::Info,
            "warn" => log::LevelFilter::Warn,
            "error" => log::LevelFilter::Error,
            _ => log::LevelFilter::Info,
        };

        env_logger::Builder::from_default_env()
            .filter_module("biodivine_algo_smt_inference", filter)
            .filter_module("inference_problem_solver", filter)
            .init();
    } else {
        env_logger::init();
    }

    // If the log level is at least `Debug`, enable verbose logging in Z3.
    if log::max_level() >= log::LevelFilter::Info {
        set_global_param("verbose", "1");
    }

    // Check the SMT-LIB export early, so that an unsupported strategy fails before the
    // (possibly large) query is built. The solver checks this again in `to_smt2`.
    if let Some(dump_path) = &args.dump_smt2 {
        if args.solver == "instantiated-lazy" {
            anyhow::bail!("{LAZY_EXPORT_ERROR}");
        }
        info!(
            "SMT-LIB export is on: the query of strategy `{}` will be written to {dump_path} instead of being solved.",
            args.solver
        );
        // An explicit `--bias-subspaces-to-any` is rejected with `--dump-smt2`, so this is
        // the default value.
        if args.bias_subspaces_to_any.unwrap_or(true) {
            info!(
                "The subspace bias (`--bias-subspaces-to-any`, on by default) is turned off for the SMT-LIB export, since SMT-LIB cannot express it."
            );
        }
    }

    let model_string = std::fs::read_to_string(&args.model_path)?;
    let psbn = BooleanNetwork::try_from(model_string.as_str()).unwrap();
    let psbn = psbn.name_implicit_parameters();

    info!("Loading observations and collecting fixed-point/trap-space specification...");

    let annotations = ModelAnnotation::from_model_string(&model_string);

    // This is a legacy way to read constraints that will be removed in the future,
    // but for now we keep it to ensure backwards compatibility.
    let mut fp_observations = BTreeMap::new();
    let mut trap_spaces = BTreeMap::new();

    // Here, iteration is safe because we are inserting into a sorted map that will be used later.
    #[allow(clippy::iter_over_hash_type)]
    if let Some(fix_node) = annotations.get_child(&["fix"]) {
        for (fp_id, fp_values) in fix_node.children() {
            let json_str = fp_values.value().expect("Missing annotation value");
            let map: BTreeMap<String, u32> =
                serde_json::from_str(json_str).expect("Failed to parse fixed-point string as JSON");
            fp_observations.insert(fp_id.to_string(), map);
        }
    }

    #[allow(clippy::iter_over_hash_type)]
    if let Some(trap_node) = annotations.get_child(&["trap"]) {
        for (trap_id, trap_values) in trap_node.children() {
            let json_str = trap_values.value().expect("Missing annotation value");
            trap_spaces.insert(trap_id.to_string(), parse_trap_space(json_str));
        }
    }

    info!(
        "Loaded {} fixed-point(s) and {} trap space(s).",
        fp_observations.len(),
        trap_spaces.len()
    );

    info!("Building solver using `{}` encoding..", args.solver);

    let mut inference_problem = InferenceProblem::<DynMonotoneBoundedIntSolver>::new();

    let base_solver = BoundedIntSolver::new_strict(z3::Solver::new());
    let mut solver: DynMonotoneBoundedIntSolver = match args.solver.as_str() {
        "quantified-individual" => Box::new(QuantifiedMonotoneSolver::new(
            base_solver,
            args.boolean_quantifier_optimization.unwrap_or(true),
        )),
        "quantified-merge" => Box::new(QuantifiedMonotoneSolver::new_merge(
            base_solver,
            args.boolean_quantifier_optimization.unwrap_or(true),
        )),
        "instantiated-eager" => Box::new(InstantiatedMonotoneSolver::new(base_solver)),
        "instantiated-lazy" => Box::new(InstantiatedMonotoneSolver::new_lazy(
            base_solver,
            args.force_lazy_reinitialization.unwrap_or(false),
            args.defer_lazy_consistency_lemmas.unwrap_or(true),
        )),
        _ => panic!("Unknown solver: {}", args.solver),
    };

    // We have to explicitly initialize the inference problem with influence graph constraints
    // to make sure the variable domains are correctly included.

    // Declare all variables:
    for var in psbn.variables() {
        let name = psbn.get_variable_name(var);
        let max_value = annotations
            .get_value(&["variable", name, "max_value"])
            .map(|it| it.parse::<u32>().unwrap())
            .unwrap_or(1);
        let var_p = inference_problem.declare_variable(name.as_str(), (0, max_value));
        assert_eq!(var_p, var);
    }

    inference_problem.initialize_regulations(psbn.as_graph())?;
    inference_problem.initialize_update_expressions(&psbn)?;
    inference_problem.initialize_monotonicity_constraints(psbn.as_graph())?;

    // Trap spaces (and essentiality below) must be encoded before constraints that call
    // update functions in ordinary assertions (fixed points, essentiality, etc.).
    // TODO: Maybe merge how we handle fixed points and trap spaces?
    for (space_name, space_values) in &trap_spaces {
        assert!(inference_problem.declare_space(space_name.as_str()));
        inference_problem.assert_constraint(SpaceIsTrapSpace::new(space_name))?;

        let space = inference_problem
            .get_space(space_name.as_str())
            .unwrap()
            .clone();
        inference_problem.assert_constraint(SpaceIsNonEmpty::new(space))?;

        let mut space_bindings = BTreeMap::new();

        // Here, we ignore observation weights (if any) and just assert them all as hard constraints:
        for (var_name, space_value) in space_values {
            let var_id = psbn
                .as_graph()
                .find_variable(var_name)
                .unwrap_or_else(|| panic!("Unknown variable: `{}`", var_name));

            // TODO: This works on Boolean variables where we already asserted SpaceIsNonEmpty which
            // makes sure that low <= high. Therefore if all three literals [0, 1, *] are possible,
            // we can skip the constraint.
            if space_value.len() == 3 {
                continue;
            }
            space_bindings.insert(var_id, space_value.clone());
        }

        if !space_bindings.is_empty() {
            inference_problem.assert_constraint(SpaceBinding::new(space_name, space_bindings))?;
        }
    }

    inference_problem.initialize_essentiality_constraints(psbn.as_graph())?;

    // Declare all fixed-points:
    for (state_name, observation) in &fp_observations {
        assert!(inference_problem.declare_state(state_name.as_str()));
        let fix_constraint = StateIsFixedPoint::new(state_name.as_str());
        inference_problem.assert_constraint(fix_constraint)?;
        // Here, we ignore observation weights (if any) and just assert them all as hard constraints:
        for (var_name, value) in observation {
            let var_id = psbn
                .as_graph()
                .find_variable(var_name)
                .unwrap_or_else(|| panic!("Unknown variable: `{}`", var_name));
            let constraint = ValueComparison::variable_assignment(state_name, var_id, *value);
            inference_problem.assert_constraint(constraint)?;
        }
    }

    inference_problem.initialize_constraints(&psbn, &annotations)?;

    info!("Inference problem initialized. Creating solver...");

    let encoder = InferenceProblemEncoder::new(
        inference_problem,
        &mut solver,
        args.propagate_observations.unwrap_or(true),
        // The bias cannot be exported, so it is not registered for an SMT-LIB export.
        args.dump_smt2.is_none() && args.bias_subspaces_to_any.unwrap_or(true),
    )?;

    if let Some(dump_path) = &args.dump_smt2 {
        // The solver is prepared now, so we can export the query if requested.
        let query = format!("(set-logic {SMT2_LOGIC})\n{}", solver.to_smt2()?);
        std::fs::write(dump_path, &query)?;
        info!(
            "Wrote SMT-LIB query ({} bytes) to {dump_path}.",
            query.len()
        );
        return Ok(());
    }

    info!("Checking for solution...");

    let result = solver.check();
    info!("Has solution? {:?}", result);

    if result == SatResult::Sat {
        if args.solutions == 1 {
            // If only one solution is requested, we can just print it.
            let model = solver.get_model().unwrap();
            print_solution_details(&encoder, &solver, &model, &psbn, &args, 0)?;
        } else if args.solutions > 1 {
            // If multiple solutions are requested, we have to iterate:
            info!("Enumeration projection: {:?}", args.projection);

            let mut iterator = InferenceProblemIterator::new(&encoder, solver, &args.projection)?;
            let mut solution_count = 1;

            while solution_count <= args.solutions {
                let Some(model) = iterator.next() else {
                    break;
                };

                info!("Found solution {solution_count}.");

                print_solution_details(
                    &encoder,
                    iterator.solver(),
                    &model,
                    &psbn,
                    &args,
                    solution_count,
                )?;

                solution_count += 1;
            }

            info!(
                "Enumerated {solution_count} solution(s) (limit: {}).",
                args.solutions
            );
        }
    }

    // Print 1/0 as the last piece of output:
    match result {
        SatResult::Unsat => println!("0"),
        SatResult::Unknown => println!("?"),
        SatResult::Sat => println!("1"),
    }

    Ok(())
}
