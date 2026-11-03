use biodivine_algo_smt_inference::bn_inference::constraints::{
    SoftConstraint, StateIsFixedPoint, ValueComparison,
};
use biodivine_algo_smt_inference::bn_inference::{
    BlockingAtom, EnumerationOptions, InferenceProblem, ProblemEncoder,
};
use biodivine_algo_smt_inference::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use biodivine_algo_smt_inference::smt_solver::extensions::projection_enumeration::PointBlockingStrategy;
use biodivine_algo_smt_inference::smt_solver::{SoftConstraintStrategy, Solver};
use biodivine_lib_param_bn::{BooleanNetwork, ModelAnnotation};
use clap::Parser;
use clap::builder::PossibleValuesParser;
use log::{debug, error, info};
use num_rational::BigRational;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::str::FromStr;
use std::time::Instant;
use z3::ast::Dynamic;
use z3::{Model, set_global_param};

fn parse_blocking_atom(input: &str) -> Result<BlockingAtom, String> {
    BlockingAtom::from_str(input).map_err(|err| err.to_string())
}

fn parse_solution_count(input: &str) -> Result<usize, String> {
    let count = input.parse::<usize>().map_err(|err| err.to_string())?;
    if count == 0 {
        return Err("the number of solutions must be at least 1".to_string());
    }
    Ok(count)
}

#[derive(Parser)]
#[clap(about = "New-stack SMT prototype for BN inference.")]
struct Arguments {
    /// Path to an AEON file with a PSBN model and fixed point annotations.
    model_path: String,

    /// If specified, a satisfying BN is saved to this file (only supported for Boolean
    /// inference problems!). When enumerating, solution index is appended before
    /// the file extension (e.g., `.2.aeon`).
    #[clap(short, long)]
    output_path: Option<String>,

    /// Used SMT monotonicity encoding type.
    ///
    // TODO: Perhaps rename this flag to `--monotonicity-encoding`. It stays `--solver`
    // for now so the benchmark harness can call this binary and the deprecated one
    // the same way.
    #[clap(long, value_parser = PossibleValuesParser::new(["instantiated-eager", "instantiated-lazy", "quantified-individual", "quantified-merge"]), default_value = "instantiated-eager")]
    solver: String,

    /// How soft constraints are treated: `hard` asserts them, `enforced` optimizes them,
    /// `forbidden` rejects any problem that contains them, `ignored` records them without enforcing.
    #[clap(long, value_parser = PossibleValuesParser::new(["hard", "enforced", "forbidden", "ignored"]), default_value = "forbidden")]
    soft_constraint_strategy: String,

    /// Automatically eliminates some simple Boolean universal quantifiers.
    /// This is relevant mainly for quantified-individual monotonicity encoding.
    #[clap(long, default_value = "true")]
    boolean_quantifier_optimization: Option<bool>,

    /// Automatically propagates exact state observations, simplifying the SMT query
    #[clap(long, default_value = "true")]
    propagate_observations: Option<bool>,

    /// If set to `true`, the solver will print the inferred update functions for all variables.
    #[clap(long, default_value = "false")]
    print_update_rules: bool,

    /// If set to `true`, the solver will also print the inferred state valuations.
    #[clap(long, default_value = "false")]
    print_state_valuations: bool,

    /// If set to `true`, the solver will also print the value of each perturbed variable
    /// (`unperturbed` for a perturbation-candidate that the solution does not perturb).
    #[clap(long, default_value = "false")]
    print_perturbations: bool,

    /// If set to `true`, the solver will also print a summary of violated soft constraints
    /// for found solutions. With `--soft-constraint-strategy=enforced`, the summary starts with
    /// the penalty bounds reported by the Z3 optimization.
    /// If `verbose` is set to `debug`, it also prints every violated constraint.
    #[clap(long, default_value = "false")]
    print_soft_constraints: bool,

    /// If set to `true`, the solver will also print every intermediate solution found during optimization,
    /// using the same print settings as for the final solution (except for printing/saving update rules).
    /// Only used with `--soft-constraint-strategy=enforced`.
    #[clap(long, default_value = "false")]
    print_intermediate_results: bool,

    /// Log level verbosity. Flag `-v` sets log level to 'info'. Manually, you can specify: 'trace', 'debug', 'info', 'warn', or 'error'.
    /// Settings 'info', 'debug' and 'trace' also enable verbose logging within Z3.
    #[arg(long, short, num_args = 0..=1, default_missing_value = "info", require_equals = true)]
    verbose: Option<String>,

    /// The number of solutions to enumerate (at least 1). May not include all unique solutions
    /// (for functions equivalent w.r.t. inference constraints, only one representative example
    /// is listed).
    #[clap(long = "solutions", default_value_t = 1, value_parser = parse_solution_count)]
    solutions: usize,

    /// Blocking atoms used for solution projection during enumeration (e.g. `*/*` = all state data,
    /// `state/*` = all data in one state, `*/var` = all variable data across states,
    /// `state/var` = variable in state, `$var` = function of var, `@*/*` = all inferred
    /// perturbation values, `@p/*` = inferred values of perturbation `p`, `@p/var` = inferred
    /// value of `var` in `p`, `@p/r->t` = inferred value of regulation `r -> t` in `p`).
    #[clap(long, value_parser = parse_blocking_atom, default_values = ["*/*", "$*", "@*/*"])]
    projection: Vec<BlockingAtom>,

    /// Which points of the update functions are blocked during enumeration (for `$` projections).
    /// `all` (default): every point, including those introduced by earlier blocks (finest, most
    /// solutions). `exclude-blocks`: all but the block points. `first-pre-check`: only the points
    /// known before the first solution (coarsest, fewest solutions). See README for details.
    #[clap(long, value_parser = PossibleValuesParser::new(["all", "exclude-blocks", "first-pre-check"]), default_value = "all")]
    fn_point_blocking_strategy: String,
}

fn soft_constraint_strategy(soft_constraint_strategy: &str) -> SoftConstraintStrategy {
    match soft_constraint_strategy {
        "hard" => SoftConstraintStrategy::HARD,
        "enforced" => SoftConstraintStrategy::ENFORCED,
        "forbidden" => SoftConstraintStrategy::FORBIDDEN,
        "ignored" => SoftConstraintStrategy::IGNORED,
        other => unreachable!("clap restricts `--soft-constraint-strategy` values: {other}"),
    }
}

fn point_blocking_strategy(strategy: &str) -> PointBlockingStrategy {
    match strategy {
        "all" => PointBlockingStrategy::All,
        "exclude-blocks" => PointBlockingStrategy::ExcludeBlocks,
        "first-pre-check" => PointBlockingStrategy::FirstPreCheck,
        other => unreachable!("clap restricts `--fn-point-blocking-strategy` values: {other}"),
    }
}

fn parse_monotonicity_encoding(
    monotonicity_encoding: &str,
) -> Result<MonotonicityEncoding, anyhow::Error> {
    match monotonicity_encoding {
        "instantiated-eager" => Ok(MonotonicityEncoding::InstantiatedEager),
        "instantiated-lazy" => Ok(MonotonicityEncoding::InstantiatedLazy),
        "quantified-individual" => Ok(MonotonicityEncoding::QuantifiedIndividual),
        "quantified-merge" => Ok(MonotonicityEncoding::QuantifiedAggregated),
        other => anyhow::bail!("Unknown solver: {other}"),
    }
}

fn print_solution_details(
    encoder: &ProblemEncoder,
    solver: Option<&Solver>,
    model: &Model,
    psbn: &BooleanNetwork,
    args: &Arguments,
    solution_index: usize,
) -> Result<(), anyhow::Error> {
    if solution_index > 0 {
        println!("<<< Solution #{solution_index} found >>>");
    }

    // Intermediate optimize models pass `solver = None` and skip update-rule decode / `.aeon` save.
    if let Some(solver) = solver {
        if let Some(output_path) = &args.output_path {
            let output_path = if solution_index > 0 {
                output_path.replace(".aeon", &format!("{solution_index}.aeon"))
            } else {
                output_path.clone()
            };
            info!("Exporting inferred Boolean network to {output_path}...");

            match encoder.decode_boolean_network(solver, model, true) {
                Ok(bn) => {
                    std::fs::write(&output_path, bn.to_string())?;
                    info!("Inferred Boolean network exported to {output_path}.");
                }
                Err(err) => {
                    error!("Unable to decode Boolean network. {err}");
                }
            }
        }

        if args.print_update_rules {
            let variables = psbn.variables().collect::<Vec<_>>();
            for (var, function) in encoder.decode_update_functions(&variables, solver, model)? {
                println!("=== Function table {} ===", psbn.get_variable_name(var));
                println!("{function}");
            }
        }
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

    if args.print_perturbations {
        println!("=== Perturbation table ===");
        for perturbation in encoder.problem.perturbations() {
            let values = encoder
                .decode_perturbation(&perturbation, model)
                .into_iter()
                .map(|(element, value)| {
                    let value = value.map_or("unperturbed".to_string(), |it| it.to_string());
                    format!("{} = {value}", element.name(&encoder.problem))
                })
                .collect::<Vec<_>>();
            println!("Perturbation `{perturbation}`: {}", values.join(", "));
        }
    }

    if args.print_soft_constraints {
        println!("=== Constraint satisfaction ===");
        // Bounds reported by Z3 for the optimization that produced this solution. During
        // enumeration, each solution is optimal among those not blocked yet, so the bounds
        // are specific to this solution.
        if let Some(solver) = solver
            && solver.soft_constraint_strategy() == SoftConstraintStrategy::ENFORCED
        {
            println!("Reported by Z3:");
            print_priority_class_bounds(encoder, solver)?;
        }
        println!("Evaluated in the model:");
        print_violated_clauses(encoder, model)?;
    }

    Ok(())
}

/// Print summary statistics about violated soft constraints (and the actual constraints).
fn print_violated_clauses(encoder: &ProblemEncoder, model: &Model) -> Result<(), anyhow::Error> {
    #[derive(Default)]
    struct ViolationStats {
        total: BigRational,
        violated: BigRational,
        violated_constraints: u32,
        total_constraints: u32,
    }

    let mut per_class_data: BTreeMap<u32, ViolationStats> = BTreeMap::new();

    for (constraint, perturbation) in encoder.problem.constraints() {
        let Some(constraint) = constraint.downcast_ref::<SoftConstraint>() else {
            continue;
        };

        let data = per_class_data.entry(constraint.priority_class).or_default();
        data.total += &constraint.weight;
        data.total_constraints += 1;

        let formula = if let Some(name) = perturbation {
            let perturbed = encoder.perturbation_encoder(name);
            constraint.constraint.mk_assertion(&perturbed)?
        } else {
            constraint.constraint.mk_assertion(encoder)?
        };

        let is_satisfied = model
            .eval(&formula, true)
            .and_then(|it| it.as_bool())
            .expect("Constraint cannot be evaluated.");

        if !is_satisfied {
            data.violated_constraints += 1;
            data.violated += &constraint.weight;
            debug!("Violated: `{constraint:?}`");
        }
    }

    for (cls, data) in per_class_data.iter() {
        println!(
            "Priority class `{cls}` model penalty: `{}` out of `{}` across `{}` out of `{}` constraints.",
            data.violated, data.total, data.violated_constraints, data.total_constraints,
        );
    }

    Ok(())
}

/// Print Optimize objective bounds for each soft-constraint priority class.
///
/// TODO: This code should be simplified once we have a nicer way of handling priority classes.
fn print_priority_class_bounds(
    encoder: &ProblemEncoder,
    solver: &Solver,
) -> Result<(), anyhow::Error> {
    let mut priority_classes = BTreeSet::new();
    for (c, _) in encoder.problem.constraints() {
        let Some(c) = c.downcast_ref::<SoftConstraint>() else {
            continue;
        };
        priority_classes.insert(c.priority_class);
    }
    for cls in 0..priority_classes.len() {
        let cls = u32::try_from(cls)?;
        println!(
            "Priority class `{cls}` penalty bounds: [{}, {}]",
            format_bound(solver.get_lower(cls)),
            format_bound(solver.get_upper(cls)),
        );
    }
    Ok(())
}

/// Format z3's `Optimize` objective bound as an integer or a fraction (e.g., `1` or `3/2`).
/// Other values (e.g., infinite bounds) use the Z3 representation, and a missing bound is `?`.
fn format_bound(bound: Option<Dynamic>) -> String {
    let Some(bound) = bound else {
        return "?".to_string();
    };
    let rational = if let Some(value) = bound.as_int().and_then(|it| it.as_i64()) {
        Some((value, 1))
    } else {
        bound.as_real().and_then(|it| it.as_rational())
    };
    match rational {
        Some((numerator, 1)) => numerator.to_string(),
        Some((numerator, denominator)) => format!("{numerator}/{denominator}"),
        None => bound.to_string(),
    }
}

fn main() -> Result<(), anyhow::Error> {
    let args = Arguments::parse();
    let soft_strategy = soft_constraint_strategy(&args.soft_constraint_strategy);
    let monotonicity_encoding = parse_monotonicity_encoding(&args.solver)?;
    let args = Rc::new(args);
    let start = Instant::now();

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
            .filter_module("solver_prototype", filter)
            .init();
    } else {
        env_logger::init();
    }

    if log::max_level() >= log::LevelFilter::Info {
        set_global_param("verbose", "1");
    }

    let model_string = std::fs::read_to_string(&args.model_path)?;
    let psbn = BooleanNetwork::try_from(model_string.as_str()).map_err(anyhow::Error::msg)?;
    let psbn = Rc::new(psbn.name_implicit_parameters());

    info!("Loading observations and collecting fixed-point specification...");

    let annotations = ModelAnnotation::from_model_string(&model_string);

    // Legacy `#fix` JSON observations. Keep for backwards compatibility with the old CLI.
    let mut observations = BTreeMap::new();
    #[allow(clippy::iter_over_hash_type)]
    if let Some(fix_node) = annotations.get_child(&["fix"]) {
        for (fp_id, fp_values) in fix_node.children() {
            let json_str = fp_values.value().expect("Missing annotation value");
            let map: BTreeMap<String, u32> =
                serde_json::from_str(json_str).expect("Failed to parse fixed-point string as JSON");
            observations.insert(fp_id.to_string(), map);
        }
    }

    info!(
        "Building solver using `{}` soft constraint strategy and `{}` monotonicity encoding..",
        args.soft_constraint_strategy, args.solver
    );

    let mut inference_problem = InferenceProblem::new();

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
    inference_problem.initialize_regulation_constraints(psbn.as_graph())?;

    for (state_name, observation) in &observations {
        assert!(inference_problem.declare_state(state_name.as_str()));
        inference_problem.assert_constraint(StateIsFixedPoint::new(state_name.as_str()))?;
        for (var_name, value) in observation {
            let var_id = psbn
                .as_graph()
                .find_variable(var_name)
                .unwrap_or_else(|| panic!("Unknown variable: `{var_name}`"));
            inference_problem.assert_constraint(ValueComparison::variable_assignment(
                state_name, var_id, *value,
            ))?;
        }
    }

    inference_problem.initialize_constraints_and_weights(&psbn, &annotations)?;

    info!("Inference problem initialized. Creating solver...");

    let mut encoder = ProblemEncoder::prepare(
        inference_problem,
        args.propagate_observations.unwrap_or(true),
        monotonicity_encoding,
        args.boolean_quantifier_optimization.unwrap_or(true),
    )?;
    if !encoder.check_sidecars()? {
        info!("Sidecar check is UNSAT.");
        println!("0");
        return Ok(());
    }

    // Set up solution enumeration only if user requested multiple solutions.
    let enumeration = (args.solutions > 1).then(|| EnumerationOptions {
        projection: args.projection.clone(),
        max_solutions: Some(args.solutions),
        point_blocking_strategy: point_blocking_strategy(&args.fn_point_blocking_strategy),
    });
    let mut solver = encoder.into_solver(soft_strategy, enumeration.as_ref())?;
    let encoder = Rc::new(encoder);

    if args.print_intermediate_results && soft_strategy == SoftConstraintStrategy::ENFORCED {
        let args_copy = args.clone();
        let psbn_copy = psbn.clone();
        let encoder_copy = encoder.clone();
        solver.register_model_handler(Box::new(move |model| {
            info!(
                "New solution found. Elapsed: {}ms.",
                start.elapsed().as_millis()
            );
            print_solution_details(
                encoder_copy.as_ref(),
                None,
                model,
                psbn_copy.as_ref(),
                args_copy.as_ref(),
                0,
            )
            .expect("Failed to report intermediate solution");
        }))?;
    }

    info!("Checking for solution...");

    let sat = if args.solutions > 1 {
        info!("Enumeration projection: {:?}", args.projection);
        let found = solver.check_enumerate(|solver, model, index| {
            info!("Found valid solution {index}.");
            print_solution_details(&encoder, Some(solver), model, &psbn, &args, index)
        })?;
        found > 0
    } else {
        match solver.check()? {
            Some(model) => {
                print_solution_details(&encoder, Some(&solver), &model, &psbn, &args, 0)?;
                true
            }
            None => false,
        }
    };
    info!("Has solution? {sat}");

    if sat {
        println!("1");
    } else {
        println!("0");
    }

    Ok(())
}
