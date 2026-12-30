use biodivine_algo_smt_inference::bn_inference::constraints::SoftConstraint;
use biodivine_algo_smt_inference::bn_inference::{
    BlockingAtom, DEFAULT_MAX_SPEC_EXPANSION_ARITY, EnumerationOptions, ExtremalTrapSpacesOptions,
    InferenceProblem, ProblemEncoder, TrapSpaceExtremum, for_each_extremal_trap_space,
};
use biodivine_algo_smt_inference::smt_solver::extensions::all_fixed_points_cegar::{
    AllFixedPointsCegarExtension, DEFAULT_MAX_CEX_PER_PROP_PER_ROUND,
};
use biodivine_algo_smt_inference::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use biodivine_algo_smt_inference::smt_solver::extensions::projection_enumeration::PointBlockingStrategy;
use biodivine_algo_smt_inference::smt_solver::extensions::trap_spaces::{
    InstantiatedEagerTrapSpaces, InstantiatedLazyTrapSpaces,
};
use biodivine_algo_smt_inference::smt_solver::utils::{IntFunction, model_eval_bool};
use biodivine_algo_smt_inference::smt_solver::{
    DEFAULT_CNF_EXPANSION_CUTOFF, SoftConstraintStrategy, Solver,
};
use biodivine_lib_param_bn::{BooleanNetwork, ModelAnnotation, VariableId};
use clap::builder::PossibleValuesParser;
use clap::{Args, Parser, Subcommand};
use log::{debug, error, info};
use num_rational::BigRational;
use num_traits::Zero;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::str::FromStr;
use std::time::Instant;
use z3::ast::Dynamic;
use z3::{Model, set_global_param};

fn parse_blocking_atom(input: &str) -> Result<BlockingAtom, String> {
    BlockingAtom::from_str(input).map_err(|err| err.to_string())
}

/// Parse a count of `what` that must be at least 1.
fn parse_positive_count(input: &str, what: &str) -> Result<usize, String> {
    let count = input.parse::<usize>().map_err(|err| err.to_string())?;
    if count == 0 {
        return Err(format!("the number of {what} must be at least 1"));
    }
    Ok(count)
}

fn parse_solution_count(input: &str) -> Result<usize, String> {
    parse_positive_count(input, "solutions")
}

fn parse_cex_per_prop_per_round(input: &str) -> Result<usize, String> {
    parse_positive_count(input, "counterexamples per property and round")
}

// SMT solver and encoding options shared by all commands. They are global clap arguments, so
// they may be given before or after the command name.
#[derive(Args, Clone, Debug)]
struct SolverOptions {
    /// Used SMT monotonicity encoding type.
    ///
    // TODO: Perhaps rename this flag to `--monotonicity-encoding`. It stays `--solver`
    // for now so the benchmark harness can call this binary and the deprecated one
    // the same way.
    #[clap(long, global = true, value_parser = PossibleValuesParser::new(["instantiated-eager", "instantiated-lazy", "quantified-individual", "quantified-merge"]), default_value = "instantiated-eager")]
    solver: String,

    /// Automatically eliminates some simple Boolean universal quantifiers.
    /// This is relevant mainly for quantified-individual monotonicity encoding.
    #[clap(long, global = true, default_value = "true")]
    boolean_quantifier_optimization: Option<bool>,

    /// Automatically propagates exact state observations and the space bounds fixed by trap-space
    /// bindings, simplifying the SMT query
    #[clap(long, global = true, default_value = "true")]
    propagate_observations: Option<bool>,

    /// A search heuristic that makes the solver prefer `*` for space values that are not
    /// directly specified. This can help reduce the number of added trap space lemmas (under
    /// instantiated strategies). It changes only which solution is found first, not which
    /// solutions exist.
    #[clap(long, global = true, default_value = "true")]
    bias_subspaces_to_any: Option<bool>,

    /// When solving a problem involving trap space constraints with the `instantiated-lazy`
    /// strategy, only add the consistency lemmas between the trap spaces of an update function
    /// once its other trap-space lemmas hold. Currently enabled by default.
    #[clap(long, global = true, default_value = "true")]
    defer_lazy_consistency_lemmas: Option<bool>,

    /// When solving a problem involving trap space constraints with an `instantiated-*` strategy,
    /// a consistency lemma between two trap spaces whose CNF has at most this many clauses is
    /// asserted as that CNF, a larger one as a single disjunction (`0`: always a single
    /// disjunction).
    #[clap(long, global = true, default_value_t = DEFAULT_CNF_EXPANSION_CUTOFF)]
    cnf_expansion_cutoff: u64,

    /// The largest number of non-monotone arguments of a fully specified update function whose
    /// trap-space or cube specification is expanded into a quantifier-free formula (`2^k`
    /// extreme-point inputs for `k` non-monotone arguments). With no declared monotone arguments
    /// this is its arity. Functions with more non-monotone arguments keep a quantified
    /// specification, which Z3 may fail to decide when the space bounds are symbolic.
    #[clap(long, global = true, default_value_t = DEFAULT_MAX_SPEC_EXPANSION_ARITY)]
    max_spec_expansion_arity: usize,

    /// Log level verbosity. Flag `-v` sets log level to 'info'. Manually, you can specify: 'trace', 'debug', 'info', 'warn', or 'error'.
    /// Settings 'info', 'debug' and 'trace' also enable verbose logging within Z3.
    #[arg(
        long,
        short,
        global = true,
        num_args = 0..=1,
        default_missing_value = "info",
        require_equals = true,
        value_parser = ["trace", "debug", "info", "warn", "error"]
    )]
    verbose: Option<String>,
}

#[derive(Parser)]
#[clap(about = "New-stack SMT prototype for BN inference.")]
struct Cli {
    #[command(flatten)]
    solver: SolverOptions,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Infer a model (and optionally enumerate solutions).
    Infer(InferArgs),
    /// Enumerate maximal trap spaces of a declared candidate space.
    #[command(name = "maximal-trap-spaces")]
    MaximalTrapSpaces(ExtremalTrapSpacesArgs),
    /// Enumerate minimal trap spaces of a declared candidate space.
    #[command(name = "minimal-trap-spaces")]
    MinimalTrapSpaces(ExtremalTrapSpacesArgs),
}

/// Options of the `infer` command.
#[derive(Args)]
struct InferArgs {
    /// Path to an AEON file with a PSBN model and fixed point annotations.
    model_path: String,

    /// If specified, a satisfying BN is saved to this file (only supported for Boolean
    /// inference problems!). When enumerating, the solution index is inserted before the `.aeon`
    /// extension, or appended if there is none (e.g., `out.aeon` -> `out.2.aeon`).
    #[clap(short, long)]
    output_path: Option<String>,

    /// How soft constraints are treated: `hard` asserts them, `enforced` optimizes them,
    /// `forbidden` rejects any problem that contains them, `ignored` records them without enforcing.
    #[clap(long, value_parser = PossibleValuesParser::new(["hard", "enforced", "forbidden", "ignored"]), default_value = "forbidden")]
    soft_constraint_strategy: String,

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
    /// the penalty bounds reported by the Z3 optimization. Soft `all_fixed_points` properties are
    /// included in the per-class penalties; a line per property then only details its number of
    /// violating fixed points.
    /// If `verbose` is set to `debug`, it also prints every violated constraint.
    #[clap(long, default_value = "false")]
    print_soft_constraints: bool,

    /// If set to `true`, the solver will also print every intermediate solution found during optimization,
    /// using the same print settings as for the final solution (except for printing/saving update rules).
    /// Only used with `--soft-constraint-strategy=enforced`. When enumerating (`--solutions`), this
    /// applies to every solution, so the intermediate results are interleaved with the solutions.
    #[clap(long, default_value = "false")]
    print_intermediate_results: bool,

    /// Log level verbosity. Flag `-v` sets log level to 'info'. Manually, you can specify: 'trace', 'debug', 'info', 'warn', or 'error'.
    /// Settings 'info', 'debug' and 'trace' also enable verbose logging within Z3.
    #[arg(
        long,
        short,
        num_args = 0..=1,
        default_missing_value = "info",
        require_equals = true,
        value_parser = ["trace", "debug", "info", "warn", "error"]
    )]
    verbose: Option<String>,

    /// The number of solutions to enumerate (at least 1). May not include all unique solutions
    /// (for functions equivalent w.r.t. inference constraints, only one representative example
    /// is listed).
    #[clap(long = "solutions", default_value_t = 1, value_parser = parse_solution_count)]
    solutions: usize,

    /// Items in which enumerated solutions must differ (repeatable; see README for details):
    ///   - states: `*/*` all, `state/*` one state, `*/var` one variable in all states,
    ///     `state/var` one variable in one state
    ///   - spaces: `#*/*` all, `#space/*` one space, `#*/var` one variable in all spaces,
    ///     `#space/var` one variable in one space (its value: `0` = [0, 0], `1` = [1, 1],
    ///     or `*` = [0, 1])
    ///   - functions: `$*` all, `$var` the update function of `var`
    ///   - perturbations: `@*/*` all, `@p/*` all of perturbation `p`, `@p/var` variable `var`
    ///     in `p`, `@p/r->t` regulation `r -> t` in `p`
    ///   - soft constraints: `%soft` maximal sets of satisfied soft constraints (requires
    ///     `--soft-constraint-strategy=enforced`)
    #[clap(long, verbatim_doc_comment, value_parser = parse_blocking_atom, default_values = ["*/*", "#*/*", "$*", "@*/*"])]
    projection: Vec<BlockingAtom>,

    /// Which points of the update functions are blocked during enumeration (for `$` projections).
    /// `all` (default): every point, including those introduced by earlier blocks (finest, most
    /// solutions). `exclude-blocks`: all but the block points. `first-pre-check`: only the points
    /// known before the first solution (coarsest, fewest solutions). See README for details.
    #[clap(long, value_parser = PossibleValuesParser::new(["all", "exclude-blocks", "first-pre-check"]), default_value = "all")]
    fn_point_blocking_strategy: String,

    /// When enumerating, only report optimal solutions (those with the same penalty as the first
    /// one) and stop afterwards. Requires `--soft-constraint-strategy=enforced`.
    #[clap(long, default_value = "false")]
    optimal_only: bool,

    /// The maximum number of counterexamples (at least 1) found in one CEGAR round, per each CEGAR-solved
    /// property (such as `all_fixed_points`). Each counterexample adds one lemma to the main solver; the total
    /// over all rounds is not limited.
    #[clap(long, default_value_t = DEFAULT_MAX_CEX_PER_PROP_PER_ROUND, value_parser = parse_cex_per_prop_per_round)]
    cegar_max_cex_per_prop_per_round: usize,

    /// If set to `true`, the solver also prints every candidate network that CEGAR rejects (for
    /// `all_fixed_points` properties) based on the selected print options.
    #[clap(long, default_value = "false")]
    print_cegar_candidates: bool,
}

/// Options shared by the `maximal-trap-spaces` and `minimal-trap-spaces` commands.
#[derive(Args)]
struct ExtremalTrapSpacesArgs {
    /// Path to an AEON file with a PSBN model and annotations.
    model_path: String,

    /// Name of the candidate space declared in the input model (e.g., `space : declare : M`).
    /// The model can constrain this space with position relations or variable bindings; the
    /// enumerator adds trapness and extremality (maximality or minimality) itself.
    #[clap(long, value_name = "NAME")]
    space: String,

    /// Maximum number of trap spaces to report (at least 1; unlimited by default).
    #[clap(long = "solutions", value_parser = parse_solution_count)]
    solutions: Option<usize>,

    /// Named concrete fixed perturbation whose perturbed network is used to evaluate trap spaces.
    /// The perturbation must be declared in the model and must not use candidate (`may`) or
    /// inferred (`?`) entries.
    #[clap(long)]
    perturbation: Option<String>,

    /// Maximum number of non-monotonic `*` regulators for which the `¬TrapSpace(X)` blocker
    /// enumerates the box's input points concretely instead of using a fresh witness constant.
    /// Monotonic regulators take only their worst-case extreme value. Default: 5.
    #[clap(long, default_value_t = 5)]
    witness_expansion_cutoff: usize,

    /// Output format: `text` prints one `space: var = value, ...` line per space, `json` prints
    /// an array of objects mapping variable names to `"0"`, `"1"`, or `"*"`.
    #[clap(long, value_parser = PossibleValuesParser::new(["text", "json"]), default_value = "text")]
    output_format: String,
}

/// The selected output format of the trap-space enumeration commands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OutputFormat {
    Text,
    Json,
}

fn parse_output_format(output_format: &str) -> Result<OutputFormat, anyhow::Error> {
    match output_format {
        "text" => Ok(OutputFormat::Text),
        "json" => Ok(OutputFormat::Json),
        other => anyhow::bail!("Unknown output format: {other}"),
    }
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

/// Whether any part of a solution is printed (besides its header).
fn has_printable_details(args: &InferArgs) -> bool {
    args.print_update_rules
        || args.print_state_valuations
        || args.print_perturbations
        || args.print_soft_constraints
}

/// Save (if requested) and print a solution. `index` is `None` when not enumerating, in which
/// case the header is only printed together with some details.
fn report_solution(
    encoder: &ProblemEncoder,
    solver: &Solver,
    model: &Model,
    psbn: &BooleanNetwork,
    args: &InferArgs,
    index: Option<usize>,
) -> Result<(), anyhow::Error> {
    if let Some(output_path) = &args.output_path {
        let output_path = match index {
            Some(index) => numbered_output_path(output_path, index),
            None => output_path.clone(),
        };
        info!("Exporting inferred Boolean network to {output_path}...");
        match encoder.decode_boolean_network(solver, model, true) {
            Ok(bn) => {
                std::fs::write(&output_path, bn.to_string())?;
                info!("Inferred Boolean network exported to {output_path}.");
            }
            Err(err) => {
                error!("Unable to decode the Boolean network: {err}.");
            }
        }
    }

    if index.is_some() || has_printable_details(args) {
        println!("=== Solution #{} ===", index.unwrap_or(1));
    }
    print_details(encoder, Some(solver), model, psbn, args)
}

/// The output path of the `index`-th solution: `out.aeon` -> `out.<index>.aeon`, and any other
/// path (without the `.aeon` extension) -> `<path>.<index>`.
fn numbered_output_path(path: &str, index: usize) -> String {
    match path.strip_suffix(".aeon") {
        Some(stem) => format!("{stem}.{index}.aeon"),
        None => format!("{path}.{index}"),
    }
}

/// Print the `--- Update functions ---` section with the rules of the given decoded `functions`.
fn print_update_rules(
    encoder: &ProblemEncoder,
    psbn: &BooleanNetwork,
    functions: &BTreeMap<VariableId, IntFunction>,
) {
    println!("--- Update functions ---");
    for (var, function) in functions {
        let regulators = encoder.problem[*var]
            .regulators_iter()
            .map(|it| psbn.get_variable_name(it).clone())
            .collect::<Vec<_>>();
        println!(
            "{}({}):",
            psbn.get_variable_name(*var),
            regulators.join(", ")
        );
        for rule in function.rules(&regulators) {
            println!("    {rule}");
        }
    }
}

/// Print a candidate that CEGAR rejected: the counterexamples per property, then the parts
/// selected by `args`, with the update rules of the checked `functions`.
fn print_cegar_candidate(
    encoder: &ProblemEncoder,
    model: &Model,
    functions: &BTreeMap<String, IntFunction>,
    counterexamples: &[(String, Vec<Vec<u32>>)],
    psbn: &BooleanNetwork,
    args: &InferArgs,
) -> Result<(), anyhow::Error> {
    // First print the counterexample fixed-points.
    println!("--- Counterexamples ---");
    for (label, valuations) in counterexamples {
        for valuation in valuations {
            let values = psbn
                .variables()
                .zip(valuation)
                .map(|(var, value)| format!("{} = {value}", psbn.get_variable_name(var)))
                .collect::<Vec<_>>();
            println!("{label}: {}", values.join(", "));
        }
    }

    // Now print the rest of the details about the candidate.
    if args.print_update_rules {
        print_update_rules(encoder, psbn, &encoder.complete_update_functions(functions));
    }
    print_details(encoder, None, model, psbn, args)?;
    if !has_printable_details(args) {
        println!();
    }
    Ok(())
}

/// Print the parts of a model selected by `args`, followed by an empty line (if anything is
/// printed). Intermediate optimization models pass `solver = None`, which skips the update
/// functions and the Z3 bounds.
fn print_details(
    encoder: &ProblemEncoder,
    solver: Option<&Solver>,
    model: &Model,
    psbn: &BooleanNetwork,
    args: &InferArgs,
) -> Result<(), anyhow::Error> {
    if let Some(solver) = solver
        && args.print_update_rules
    {
        let variables = psbn.variables().collect::<Vec<_>>();
        let functions = encoder.decode_update_functions(&variables, solver, model)?;
        print_update_rules(encoder, psbn, &functions);
    }

    if args.print_state_valuations {
        println!("--- States ---");
        for state in encoder.problem.non_space_states() {
            let values = encoder
                .decode_state(&state, model)
                .into_iter()
                .map(|(var, value)| format!("{} = {value}", psbn.get_variable_name(var)))
                .collect::<Vec<_>>();
            println!("{state}: {}", values.join(", "));
        }

        // A space is one line with the value of each variable (`0` = `[0, 0]`, `1` = `[1, 1]`,
        // `*` = `[0, 1]`) instead of its two bound states.
        for space in encoder.problem.spaces() {
            let values = encoder
                .decode_space(&space, model)
                .into_iter()
                .map(|(var, space_value)| {
                    let space_value = space_value.map_or("empty".to_string(), |it| it.to_string());
                    format!("{} = {space_value}", psbn.get_variable_name(var))
                })
                .collect::<Vec<_>>();
            println!("{space}: {}", values.join(", "));
        }
    }

    if args.print_perturbations {
        println!("--- Perturbations ---");
        for perturbation in encoder.problem.perturbations() {
            let values = encoder
                .decode_perturbation(&perturbation, model)
                .into_iter()
                .map(|(element, value)| {
                    let value = value.map_or("unperturbed".to_string(), |it| it.to_string());
                    format!("{} = {value}", element.name(&encoder.problem))
                })
                .collect::<Vec<_>>();
            println!("{perturbation}: {}", values.join(", "));
        }
    }

    if args.print_soft_constraints {
        println!("--- Soft constraints ---");
        print_soft_constraints(encoder, solver, model)?;
    }

    if has_printable_details(args) {
        println!();
    }
    Ok(())
}

/// Print, for each priority class, the penalty of the model and the number of violated soft
/// constraints. Under `enforced` strategy, also print the penalty bounds that Z3 reported for the
/// optimization that produced the model (during enumeration, each solution is optimal among
/// those not blocked yet, so the bounds are specific to it). With `debug` logging, every
/// violated constraint is logged.
///
/// The soft lemmas of soft `all_fixed_points` properties (one per known violating fixed point and
/// class, weighted by the properties it violates) count as soft constraints of their class, as
/// they do for Z3, and each such property gets a line with its number of violating fixed points.
/// They need the solver, so intermediate models (`solver = None`) leave them out.
///
/// TODO: This code should be simplified once we have a nicer way of handling priority classes.
fn print_soft_constraints(
    encoder: &ProblemEncoder,
    solver: Option<&Solver>,
    model: &Model,
) -> Result<(), anyhow::Error> {
    #[derive(Default)]
    struct ViolationStats {
        total: BigRational,
        violated: BigRational,
        violated_constraints: u32,
        total_constraints: u32,
    }

    let mut per_class_data: BTreeMap<u32, ViolationStats> = BTreeMap::new();

    // Go over all standard soft constraints.
    for (constraint, perturbation) in encoder.problem.constraints() {
        let Some(constraint) = constraint.downcast_ref::<SoftConstraint>() else {
            continue;
        };
        // Zero-weight soft constraints are only the placeholders that fix the order of priority
        // classes (see `initialize_constraints_and_weights`); parsed weights must be positive.
        if constraint.weight.is_zero() {
            continue;
        }

        let data = per_class_data.entry(constraint.priority_class).or_default();
        data.total += &constraint.weight;
        data.total_constraints += 1;

        let formula = if let Some(name) = perturbation {
            let perturbed = encoder.perturbation_encoder(name);
            constraint.constraint.mk_assertion(&perturbed)?
        } else {
            constraint.constraint.mk_assertion(encoder)?
        };

        let is_satisfied = model_eval_bool(&formula, model);

        if !is_satisfied {
            data.violated_constraints += 1;
            data.violated += &constraint.weight;
            debug!("Violated: `{constraint:?}`.");
        }
    }

    // Go over all `all_fixed_points` properties and their soft cegar-based lemmas.
    let mut afp_property_lines = Vec::new(); // details for additional prints
    if let Some(cegar) = solver.and_then(|it| it.find_extension::<AllFixedPointsCegarExtension>()) {
        for (class, weight, violated) in cegar.soft_lemmas(model) {
            let data = per_class_data.entry(class).or_default();
            data.total += &weight;
            data.total_constraints += 1;
            if violated {
                data.violated += &weight;
                data.violated_constraints += 1;
            }
        }
        for (index, property) in cegar.properties().iter().enumerate() {
            let Some((class, weight)) = property.soft() else {
                continue;
            };
            // The class exists even without lemmas: it has a Z3 objective (a placeholder).
            per_class_data.entry(*class).or_default();
            let violated = cegar.count_violating_fixed_points(index, model);
            afp_property_lines.push(format!(
                "    {}: {violated} violating fixed point(s), class {class}, weight {weight}",
                property.label()
            ));
        }
    }

    let optimize =
        solver.filter(|it| it.soft_constraint_strategy() == SoftConstraintStrategy::ENFORCED);
    // Z3 numbers its objectives in the order of creation, and the inference problem creates
    // them in ascending class order (see `initialize_constraints_and_weights`), so the
    // objective of a class is its position among the (sorted) classes.
    for (objective, (cls, data)) in (0u32..).zip(&per_class_data) {
        let bounds = match optimize {
            Some(solver) => format!(
                ", Z3 bounds [{}, {}]",
                format_bound(solver.get_lower(objective)),
                format_bound(solver.get_upper(objective)),
            ),
            None => String::new(),
        };
        println!(
            "class {cls}: penalty {} of {}, violated {} of {} constraints{bounds}",
            data.violated, data.total, data.violated_constraints, data.total_constraints,
        );
    }
    // Details only: the soft properties are already included in the class lines above.
    if !afp_property_lines.is_empty() {
        println!("soft all_fixed_points details (weights already included above):");
        for line in afp_property_lines {
            println!("{line}");
        }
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

fn init_logging(options: &SolverOptions) {
    if let Some(ref log_level_str) = options.verbose {
        let filter = match log_level_str.as_str() {
            "trace" => log::LevelFilter::Trace,
            "debug" => log::LevelFilter::Debug,
            "info" => log::LevelFilter::Info,
            "warn" => log::LevelFilter::Warn,
            "error" => log::LevelFilter::Error,
            _ => unreachable!("`verbose` only accepts the levels above"),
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
}

/// Load an `.aeon` model and initialize its inference problem, including soft constraint weights
/// (so that a command can decide how to handle them).
fn load_inference_problem(
    model_path: &str,
) -> Result<(Rc<BooleanNetwork>, InferenceProblem), anyhow::Error> {
    let model_string = std::fs::read_to_string(model_path)?;
    let psbn = BooleanNetwork::try_from(model_string.as_str()).map_err(anyhow::Error::msg)?;
    let psbn = Rc::new(psbn.name_implicit_parameters());

    info!("Reading the annotations of the model...");
    let annotations = ModelAnnotation::from_model_string(&model_string);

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
    inference_problem.initialize_update_expressions(psbn.as_ref())?;
    inference_problem.initialize_regulation_constraints(psbn.as_graph())?;
    inference_problem.initialize_constraints_and_weights(psbn.as_ref(), &annotations)?;

    Ok((psbn, inference_problem))
}

fn run_infer(options: &SolverOptions, args: InferArgs) -> Result<(), anyhow::Error> {
    let soft_strategy = soft_constraint_strategy(&args.soft_constraint_strategy);
    let monotonicity_encoding = parse_monotonicity_encoding(&options.solver)?;
    let args = Rc::new(args);
    let start = Instant::now();

    info!(
        "Building solver using `{}` soft constraint strategy and `{}` monotonicity encoding...",
        args.soft_constraint_strategy, options.solver
    );

    let (psbn, inference_problem) = load_inference_problem(&args.model_path)?;

    info!("Inference problem initialized. Creating solver...");

    let mut encoder = ProblemEncoder::prepare(
        inference_problem,
        options.propagate_observations.unwrap_or(true),
        monotonicity_encoding,
        options.boolean_quantifier_optimization.unwrap_or(true),
        options.max_spec_expansion_arity,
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
        optimal_only: args.optimal_only,
    });
    let mut solver = encoder.into_solver(soft_strategy, enumeration.as_ref())?;

    // Set configuration flags for the extensions.
    if let Some(all_fixed_points) = solver.find_extension_mut::<AllFixedPointsCegarExtension>() {
        all_fixed_points.set_max_cex_per_prop_per_round(args.cegar_max_cex_per_prop_per_round);
    }
    if let Some(trap_spaces) = solver.find_extension_mut::<InstantiatedEagerTrapSpaces>() {
        trap_spaces.set_cnf_expansion_cutoff(options.cnf_expansion_cutoff);
    }
    if let Some(trap_spaces) = solver.find_extension_mut::<InstantiatedLazyTrapSpaces>() {
        trap_spaces
            .set_defer_consistency_lemmas(options.defer_lazy_consistency_lemmas.unwrap_or(true));
        trap_spaces.set_cnf_expansion_cutoff(options.cnf_expansion_cutoff);
    }

    if options.bias_subspaces_to_any.unwrap_or(true) {
        encoder.bias_subspaces_to_any(&mut solver);
    }

    let encoder = Rc::new(encoder);

    // The number of the solution being optimized, and of its intermediate models so far.
    let current_solution = Rc::new(Cell::new(1usize));
    let intermediate_models = Rc::new(Cell::new(0usize));
    if args.print_intermediate_results && soft_strategy == SoftConstraintStrategy::ENFORCED {
        let args_copy = args.clone();
        let psbn_copy = psbn.clone();
        let encoder_copy = encoder.clone();
        let current_solution = current_solution.clone();
        let intermediate_models = intermediate_models.clone();
        solver.register_model_handler(Box::new(move |model| {
            info!(
                "New intermediate model found. Elapsed: {}ms.",
                start.elapsed().as_millis()
            );
            intermediate_models.set(intermediate_models.get() + 1);
            println!(
                "=== Intermediate model #{} (optimizing solution #{}) ===",
                intermediate_models.get(),
                current_solution.get()
            );
            print_details(
                encoder_copy.as_ref(),
                None,
                model,
                psbn_copy.as_ref(),
                args_copy.as_ref(),
            )
            .expect("Failed to report intermediate solution");
        }))?;
    }

    // Counter for CEGAR candidates rejected while searching the current solution.
    let cegar_candidates = Rc::new(Cell::new(0usize));
    if args.print_cegar_candidates
        && let Some(cegar) = solver.find_extension_mut::<AllFixedPointsCegarExtension>()
    {
        let args_copy = args.clone();
        let psbn_copy = psbn.clone();
        let encoder_copy = encoder.clone();
        let current_solution = current_solution.clone();
        let cegar_candidates = cegar_candidates.clone();
        cegar.set_candidate_handler(Box::new(move |model, functions, counterexamples| {
            cegar_candidates.set(cegar_candidates.get() + 1);
            println!(
                "=== CEGAR candidate #{} (solution #{}) ===",
                cegar_candidates.get(),
                current_solution.get()
            );
            print_cegar_candidate(
                encoder_copy.as_ref(),
                model,
                functions,
                counterexamples,
                psbn_copy.as_ref(),
                args_copy.as_ref(),
            )
            .expect("Failed to report a CEGAR candidate");
        }));
    }

    info!("Checking for solution...");

    let sat = if args.solutions > 1 {
        info!(
            "Solution enumeration is on: using projection {:?}.",
            args.projection
        );
        let found = solver.check_enumerate(|solver, model, index| {
            info!("Found valid solution {index}.");
            report_solution(&encoder, solver, model, &psbn, args.as_ref(), Some(index))?;
            current_solution.set(index + 1);
            // Reset the counters of intermediate models and CEGAR candidates.
            intermediate_models.set(0);
            cegar_candidates.set(0);
            Ok(())
        })?;
        found > 0
    } else {
        match solver.check()? {
            Some(model) => {
                report_solution(&encoder, &solver, &model, &psbn, args.as_ref(), None)?;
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

fn run_extremal_trap_spaces(
    options: &SolverOptions,
    args: ExtremalTrapSpacesArgs,
    extremum: TrapSpaceExtremum,
) -> Result<(), anyhow::Error> {
    let encoding = parse_monotonicity_encoding(&options.solver)?;
    let output_format = parse_output_format(&args.output_format)?;

    let (_psbn, problem) = load_inference_problem(&args.model_path)?;
    let variables = problem.variables().collect::<Vec<_>>();
    let names = variables
        .iter()
        .map(|variable| (*variable, problem[*variable].name.clone()))
        .collect::<BTreeMap<_, _>>();
    let space_name = args.space;

    let trap_options = ExtremalTrapSpacesOptions {
        extremum,
        encoding,
        propagate_observations: options.propagate_observations.unwrap_or(true),
        optimize_boolean_quantifiers: options.boolean_quantifier_optimization.unwrap_or(true),
        max_spec_expansion_arity: options.max_spec_expansion_arity,
        max_solutions: args.solutions,
        perturbation: args.perturbation,
        witness_expansion_cutoff: args.witness_expansion_cutoff,
        bias_subspaces_to_any: options.bias_subspaces_to_any.unwrap_or(true),
        defer_lazy_consistency_lemmas: options.defer_lazy_consistency_lemmas.unwrap_or(true),
        cnf_expansion_cutoff: options.cnf_expansion_cutoff,
    };

    info!(
        "Enumerating {} trap spaces of space `{space_name}`...",
        extremum.label()
    );

    match output_format {
        OutputFormat::Text => {
            for_each_extremal_trap_space(problem, &space_name, &trap_options, |space| {
                let values = variables
                    .iter()
                    .map(|variable| format!("{} = {}", names[variable], space[variable]))
                    .collect::<Vec<_>>()
                    .join(", ");
                println!("space: {values}");
                Ok(())
            })?;
        }
        OutputFormat::Json => {
            // Buffer the result so that an enumeration error cannot leave a partial JSON
            // document on stdout.
            let mut spaces = Vec::new();
            for_each_extremal_trap_space(problem, &space_name, &trap_options, |space| {
                spaces.push(space.clone());
                Ok(())
            })?;
            let objects = spaces
                .iter()
                .map(|space| {
                    variables
                        .iter()
                        .map(|variable| (names[variable].as_str(), space[variable].to_string()))
                        .collect::<BTreeMap<_, _>>()
                })
                .collect::<Vec<_>>();
            println!("{}", serde_json::to_string(&objects)?);
        }
    }

    Ok(())
}

fn main() -> Result<(), anyhow::Error> {
    let cli = Cli::parse();
    init_logging(&cli.solver);
    match cli.command {
        Commands::Infer(args) => run_infer(&cli.solver, args),
        Commands::MaximalTrapSpaces(args) => {
            run_extremal_trap_spaces(&cli.solver, args, TrapSpaceExtremum::Maximal)
        }
        Commands::MinimalTrapSpaces(args) => {
            run_extremal_trap_spaces(&cli.solver, args, TrapSpaceExtremum::Minimal)
        }
    }
}
