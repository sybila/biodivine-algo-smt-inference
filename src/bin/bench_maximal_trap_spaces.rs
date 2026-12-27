//! Internal, manual benchmark harness for maximal trap space enumeration.
//!
//! This binary is not used by CI. It has three subcommands:
//!
//! * `generate` writes synthetic and (optionally) BBM-derived `.aeon` benchmark cases plus a
//!   `cases.tsv` manifest.
//! * `run` executes the cases in separate processes, enforcing a wall-clock timeout and a
//!   resident-memory limit, and writes per-case logs, JSON, per-level CSV and a summary CSV.
//! * `single` runs one case in the current process and prints (or writes) a JSON result.
//!
//! `scripts/benchmark_maximal_trap_spaces.sh` builds the binary and wraps the `quick` and
//! `full` profiles. See `data/benchmarks/maximal-trap-spaces/README.md`.

use anyhow::{Context, Result, bail};
use biodivine_algo_smt_inference::bn_inference::constraints::VariableInSpaceBinding;
use biodivine_algo_smt_inference::bn_inference::{
    Encoder, InferenceConstraint, InferenceProblem, MaximalTrapSpacesOptions, SpaceValue,
    for_each_maximal_trap_space,
};
use biodivine_algo_smt_inference::smt_solver::Solver;
use biodivine_algo_smt_inference::smt_solver::extensions::monotonicity::MonotonicityEncoding;
use biodivine_lib_param_bn::{BinaryOp, BooleanNetwork, FnUpdate, ModelAnnotation, VariableId};
use clap::{Parser, Subcommand};
use log::{LevelFilter, Log, Metadata, Record};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use z3::ast::Bool;

/// Number of fixed points (when available) added to BBM unknown-function variants.
const FIXED_POINT_LIMIT: usize = 5;

const ALL_ENCODINGS: &[&str] = &[
    "instantiated-eager",
    "instantiated-lazy",
    "quantified-individual",
    "quantified-merge",
];

/// Name of the declared space the harness enumerates. The space is declared by the harness for
/// every case; generated models do not need to declare it.
const BENCH_SPACE: &str = "M";

#[derive(Parser)]
#[command(about = "Internal benchmarks for maximal trap space enumeration.")]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Generate `.aeon` benchmark cases and a `cases.tsv` manifest.
    Generate(GenerateArgs),
    /// Run all cases in a manifest as isolated child processes.
    Run(RunArgs),
    /// Run one case in the current process and emit a JSON result.
    Single(SingleArgs),
    /// Generate a Markdown report from a results directory.
    Report(ReportArgs),
}

#[derive(Parser)]
struct ReportArgs {
    /// Results directory containing `results.csv` and `run_info.txt`.
    #[arg(
        long,
        default_value = "data/benchmarks/maximal-trap-spaces/results/latest"
    )]
    results_dir: PathBuf,
    /// Output Markdown file (omit to print to stdout).
    #[arg(long)]
    out: Option<PathBuf>,
}

#[derive(Parser)]
struct GenerateArgs {
    /// Profile: `quick` (small, smoke-sized) or `full` (comprehensive).
    #[arg(long, default_value = "quick")]
    profile: String,
    /// Directory to write generated cases into (it is replaced).
    #[arg(long, default_value = "data/benchmarks/maximal-trap-spaces/cases")]
    out_dir: PathBuf,
    /// Root of a Biodivine Boolean Models checkout (contains `models/`).
    #[arg(long)]
    bbm_dir: Option<PathBuf>,
    /// Generate synthetic cases only, even when `--bbm-dir` is given.
    #[arg(long)]
    synthetic_only: bool,
}

#[derive(Parser)]
struct RunArgs {
    /// Directory containing `cases.tsv` and the generated models.
    #[arg(long, default_value = "data/benchmarks/maximal-trap-spaces/cases")]
    cases_dir: PathBuf,
    /// Directory for result files.
    #[arg(long, default_value = "data/benchmarks/maximal-trap-spaces/results")]
    out_dir: PathBuf,
    /// Wall-clock timeout per case in seconds.
    #[arg(long, default_value_t = 60)]
    timeout_s: u64,
    /// Resident-memory limit per case in MiB.
    #[arg(long, default_value_t = 4096)]
    memory_mb: u64,
    /// Optional limit on the number of enumerated trap spaces per case (forwarded to `single`).
    #[arg(long)]
    max_solutions: Option<usize>,
    /// Witness-expansion cutoff forwarded to `single`: expand boxes with at most this many
    /// non-monotonic `*` regulators to extreme points.
    #[arg(long, default_value_t = 5)]
    witness_expansion_cutoff: usize,
    /// Number of cases run in parallel (each in its own process).
    #[arg(long, default_value_t = 4)]
    parallel: usize,
    /// Skip tasks whose `<task_id>.json` already exists in `--out-dir`.
    #[arg(long)]
    resume: bool,
    /// Pass `--verbose` to each child and keep its solver INFO log in `<task_id>.log`.
    #[arg(long)]
    verbose: bool,
}

#[derive(Parser)]
struct SingleArgs {
    /// Path to the `.aeon` model.
    #[arg(long)]
    model: PathBuf,
    /// Name of the declared space to enumerate. The harness declares the space in the problem
    /// when the model does not declare it, and constrains it from `--target`.
    #[arg(long, default_value = BENCH_SPACE)]
    space: String,
    /// Target subspace constraint: `-` for no constraint (all `*`), or one character (`0`, `1`,
    /// `*`) per variable in model order. A `0` or `1` fixes that variable of the enumerated space
    /// (equivalent to `M ⊆ target` for a Boolean target).
    #[arg(long, default_value = "-")]
    target: String,
    /// Require the enumerated space to be a proper subspace of the universal space (`M != top`),
    /// i.e. at least one variable of the space is fixed.
    #[arg(long)]
    proper: bool,
    /// Monotonicity encoding.
    #[arg(long, default_value = "instantiated-eager")]
    encoding: String,
    /// Optional solution limit.
    #[arg(long)]
    max_solutions: Option<usize>,
    /// Maximum number of non-monotonic `*` regulators for which `¬TrapSpace(X)` is expanded to
    /// concrete extreme points. With declared monotone regulators, `0` still takes the
    /// extreme-point path for boxes without non-monotonic `*` regulators; other boxes use fresh
    /// witness constants.
    #[arg(long, default_value_t = 5)]
    witness_expansion_cutoff: usize,
    /// Write the JSON result here instead of stdout.
    #[arg(long)]
    output: Option<PathBuf>,
    /// Case identifier copied into the JSON result.
    #[arg(long)]
    case_id: Option<String>,
    /// Also mirror solver INFO logs to stderr.
    #[arg(long)]
    verbose: bool,
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    match cli.command {
        Commands::Generate(args) => generate(args),
        Commands::Run(args) => run(args),
        Commands::Single(args) => single(args),
        Commands::Report(args) => report(args),
    }
}

// ---------------------------------------------------------------------------------------------
// Single-case execution and statistics collection
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Default)]
struct LevelStats {
    level: usize,
    checks: usize,
    z3_checks: usize,
    z3_time_ms: f64,
    spaces: usize,
    blockers: usize,
    blocker_variables: usize,
    witness_applications: usize,
    witness_constants: usize,
    any_witness_arguments: usize,
    formula_terms: usize,
    elapsed_ms: u128,
}

#[derive(Clone, Debug, Default)]
struct LogStats {
    levels: Vec<LevelStats>,
    current_level: Option<LevelStats>,
    z3_checks: usize,
    z3_time_ms: f64,
    mon_lemmas: usize,
    mon_quantified: usize,
    ts_spec_lemmas: usize,
    ts_consistency_lemmas: usize,
    ts_consistency_assertions: usize,
    ts_quantified: usize,
}

impl LogStats {
    fn total_checks(&self) -> usize {
        self.levels.iter().map(|it| it.checks).sum()
    }
    fn total_z3_checks(&self) -> usize {
        self.z3_checks
            .max(self.levels.iter().map(|it| it.z3_checks).sum())
    }
    fn total_blockers(&self) -> usize {
        self.levels.iter().map(|it| it.blockers).sum()
    }
    fn total_blocker_variables(&self) -> usize {
        self.levels.iter().map(|it| it.blocker_variables).sum()
    }
    fn total_witness_applications(&self) -> usize {
        self.levels.iter().map(|it| it.witness_applications).sum()
    }
    fn total_witness_constants(&self) -> usize {
        self.levels.iter().map(|it| it.witness_constants).sum()
    }
    fn total_any_witness_arguments(&self) -> usize {
        self.levels.iter().map(|it| it.any_witness_arguments).sum()
    }
    fn total_formula_terms(&self) -> usize {
        self.levels.iter().map(|it| it.formula_terms).sum()
    }
}

struct BenchLogger {
    stats: Arc<Mutex<LogStats>>,
    write_stderr: bool,
}

impl Log for BenchLogger {
    fn enabled(&self, metadata: &Metadata) -> bool {
        metadata.level() <= log::Level::Info
    }

    fn log(&self, record: &Record) {
        if !self.enabled(record.metadata()) {
            return;
        }
        let message = format!("{}", record.args());
        {
            let mut stats = self.stats.lock().expect("benchmark logger lock poisoned");
            collect_log_stats(&mut stats, &message);
        }
        if self.write_stderr {
            eprintln!("[{}] {}", record.level(), message);
        }
    }

    fn flush(&self) {
        let _ = std::io::stderr().flush();
    }
}

fn collect_log_stats(stats: &mut LogStats, message: &str) {
    if message.starts_with("Calling the Z3 solver") {
        stats.z3_checks += 1;
        if let Some(level) = stats.current_level.as_mut() {
            level.z3_checks += 1;
        }
        return;
    }
    if let Some(rest) = message.strip_prefix("Z3 returned `")
        && let Some(index) = rest.find(" in ")
    {
        let token = rest[index + 4..]
            .split_whitespace()
            .next()
            .unwrap_or("")
            .trim_end_matches('.');
        if let Some(ms) = parse_duration_ms(token) {
            stats.z3_time_ms += ms;
            if let Some(level) = stats.current_level.as_mut() {
                level.z3_time_ms += ms;
            }
        }
        return;
    }
    if let Some(rest) = message.strip_prefix("Maximal trap spaces: level_start ") {
        let fields = parse_kv(rest);
        let level = fields
            .get("level")
            .and_then(|it| it.parse().ok())
            .unwrap_or(0);
        stats.current_level = Some(LevelStats {
            level,
            ..LevelStats::default()
        });
        return;
    }
    if let Some(rest) = message.strip_prefix("Maximal trap spaces: level_done ") {
        let fields = parse_kv(rest);
        let previous = stats.current_level.take().unwrap_or_default();
        let number = |key: &str| {
            fields
                .get(key)
                .and_then(|it| it.parse::<usize>().ok())
                .unwrap_or(0)
        };
        let level = LevelStats {
            level: number("level"),
            checks: number("checks"),
            z3_checks: previous.z3_checks,
            z3_time_ms: previous.z3_time_ms,
            spaces: number("spaces"),
            blockers: number("blockers"),
            blocker_variables: number("blocker_variables"),
            witness_applications: number("witness_applications"),
            witness_constants: number("witness_constants"),
            any_witness_arguments: number("any_witness_arguments"),
            formula_terms: number("formula_terms"),
            elapsed_ms: number("elapsed_ms") as u128,
        };
        stats.levels.push(level);
        return;
    }

    let Some(rest) = message
        .strip_prefix("Monotonicity: ")
        .or_else(|| message.strip_prefix("Trap spaces: "))
    else {
        return;
    };
    let is_monotonicity = message.starts_with("Monotonicity: ");
    let first = rest
        .split_whitespace()
        .next()
        .and_then(|it| it.parse::<usize>().ok());
    let violated = rest.strip_prefix("the model violates ");
    let violated_first = violated
        .and_then(|it| it.split_whitespace().next())
        .and_then(|it| it.parse::<usize>().ok());

    if is_monotonicity {
        if rest.contains("quantified formula") {
            stats.mon_quantified += first.unwrap_or(0);
        } else if rest.contains("lemma(s) generated") {
            stats.mon_lemmas += first.unwrap_or(0);
        } else if rest.contains("lemma(s)") && violated_first.is_some() {
            stats.mon_lemmas += violated_first.unwrap_or(0);
        }
    } else if rest.contains("quantified specification") {
        stats.ts_quantified += first.unwrap_or(0);
    } else if rest.contains("specification lemma") {
        if let Some(count) = first {
            stats.ts_spec_lemmas += count;
        } else if let Some(count) = violated_first {
            stats.ts_spec_lemmas += count;
        }
    } else if rest.contains("consistency lemma") {
        if let Some(count) = first.or(violated_first) {
            stats.ts_consistency_lemmas += count;
        }
        if let Some(assertions) = rest
            .split(", as ")
            .nth(1)
            .and_then(|it| it.split_whitespace().next())
            .and_then(|it| it.parse::<usize>().ok())
        {
            stats.ts_consistency_assertions += assertions;
        }
    }
}

fn parse_duration_ms(token: &str) -> Option<f64> {
    let token = token.trim_end_matches('.');
    for (suffix, scale) in [
        ("ms", 1.0),
        ("µs", 1e-3),
        ("us", 1e-3),
        ("ns", 1e-6),
        ("s", 1e3),
    ] {
        if let Some(number) = token.strip_suffix(suffix)
            && let Ok(value) = number.parse::<f64>()
        {
            return Some(value * scale);
        }
    }
    None
}

fn parse_kv(input: &str) -> BTreeMap<&str, &str> {
    input
        .split_whitespace()
        .filter_map(|token| token.split_once('='))
        .collect()
}

fn parse_encoding(name: &str) -> Result<MonotonicityEncoding> {
    match name {
        "instantiated-eager" => Ok(MonotonicityEncoding::InstantiatedEager),
        "instantiated-lazy" => Ok(MonotonicityEncoding::InstantiatedLazy),
        "quantified-individual" => Ok(MonotonicityEncoding::QuantifiedIndividual),
        "quantified-merge" => Ok(MonotonicityEncoding::QuantifiedAggregated),
        other => bail!("Unknown encoding `{other}` (expected one of {ALL_ENCODINGS:?})"),
    }
}

fn load_problem(model_path: &Path) -> Result<(InferenceProblem, BooleanNetwork, Vec<VariableId>)> {
    let model_string = fs::read_to_string(model_path)
        .with_context(|| format!("reading model {}", model_path.display()))?;
    let parsed = BooleanNetwork::try_from(model_string.as_str()).map_err(anyhow::Error::msg)?;
    let psbn = parsed.name_implicit_parameters();
    let annotations = ModelAnnotation::from_model_string(&model_string);

    let mut problem = InferenceProblem::new();
    for var in psbn.variables() {
        let name = psbn.get_variable_name(var);
        let max_value = annotations
            .get_value(&["variable", name.as_str(), "max_value"])
            .and_then(|it| it.parse::<u32>().ok())
            .unwrap_or(1);
        let declared = problem.declare_variable(name.as_str(), (0, max_value));
        if declared != var {
            bail!(
                "variable order mismatch while reading {}",
                model_path.display()
            );
        }
    }
    problem.initialize_regulations(psbn.as_graph())?;
    problem.initialize_update_expressions(&psbn)?;
    problem.initialize_regulation_constraints(psbn.as_graph())?;
    problem.initialize_constraints_and_weights(&psbn, &annotations)?;
    let variables = problem.variables().collect::<Vec<_>>();
    Ok((problem, psbn, variables))
}

/// Requires the declared space to be a proper subspace of the universal space: at least one of
/// its variables is fixed. This reworks the old `include_target = false` benchmark option: the
/// library enumerator itself has no target notion, so "maximal proper trap spaces" is expressed
/// as an ordinary constraint on the enumerated space.
#[derive(Debug)]
struct ProperSpace {
    space: String,
}

impl InferenceConstraint for ProperSpace {
    fn validate(&self, problem: &InferenceProblem) -> Result<()> {
        if problem.get_space(&self.space).is_none() {
            bail!("Space `{}` is not declared.", self.space);
        }
        Ok(())
    }

    fn assert_self(&self, encoder: &dyn Encoder, solver: &mut Solver) -> Result<()> {
        let space = encoder
            .problem()
            .get_space(&self.space)
            .expect("the space is validated");
        let fixed = encoder
            .problem()
            .variables()
            .map(|variable| {
                let low = encoder
                    .state_atom(space.low(), variable)
                    .as_bool()
                    .expect("benchmark spaces are Boolean")
                    .clone();
                let high = encoder
                    .state_atom(space.high(), variable)
                    .as_bool()
                    .expect("benchmark spaces are Boolean")
                    .clone();
                low.iff(&high)
            })
            .collect::<Vec<_>>();
        solver.assert(&Bool::or(&fixed))?;
        Ok(())
    }
}

/// Declare `space` in `problem`, bind the target subspace constraints from `target` (`0` / `1`
/// fix the variable, `*` leaves it free, which is equivalent to `M ⊆ target` for Boolean models),
/// and optionally require the space to be proper.
fn apply_space_constraints(
    mut problem: InferenceProblem,
    space: &str,
    target: &BTreeMap<VariableId, SpaceValue>,
    proper: bool,
) -> Result<InferenceProblem> {
    if problem.get_space(space).is_none() {
        problem.declare_space(space)?;
    }
    for (variable, value) in target {
        if *value == SpaceValue::Any {
            continue;
        }
        problem.assert_constraint(VariableInSpaceBinding::new(
            space,
            *variable,
            BTreeSet::from([*value]),
        ))?;
    }
    if proper {
        problem.assert_dyn_constraint(Box::new(ProperSpace {
            space: space.to_string(),
        }))?;
    }
    Ok(problem)
}

fn parse_target(variables: &[VariableId], spec: &str) -> Result<BTreeMap<VariableId, SpaceValue>> {
    let values: Vec<SpaceValue> = if spec == "-" {
        vec![SpaceValue::Any; variables.len()]
    } else {
        let chars = spec.chars().collect::<Vec<_>>();
        if chars.len() != variables.len() {
            bail!(
                "target space `{spec}` must be `-` or exactly {} characters (one per variable, in model order)",
                variables.len()
            );
        }
        chars
            .into_iter()
            .map(|ch| match ch {
                '0' => Ok(SpaceValue::Zero),
                '1' => Ok(SpaceValue::One),
                '*' => Ok(SpaceValue::Any),
                other => bail!("invalid target character `{other}` (expected 0, 1 or *)"),
            })
            .collect::<Result<Vec<_>>>()?
    };
    Ok(variables
        .iter()
        .zip(values)
        .map(|(variable, value)| (*variable, value))
        .collect::<BTreeMap<_, _>>())
}

fn peak_rss_kb() -> u64 {
    let Ok(status) = fs::read_to_string("/proc/self/status") else {
        return 0;
    };
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest
                .split_whitespace()
                .next()
                .and_then(|it| it.parse().ok())
                .unwrap_or(0);
        }
    }
    0
}

fn single(args: SingleArgs) -> Result<()> {
    let stats = Arc::new(Mutex::new(LogStats::default()));
    let logger = BenchLogger {
        stats: stats.clone(),
        write_stderr: args.verbose,
    };
    log::set_boxed_logger(Box::new(logger))
        .map_err(|err| anyhow::anyhow!("failed to install benchmark logger: {err}"))?;
    log::set_max_level(LevelFilter::Info);

    let result = run_single_inner(&args, &stats);
    let value = match result {
        Ok((variables, spaces, elapsed, stats)) => json!({
            "status": "ok",
            "case_id": args.case_id,
            "encoding": args.encoding,
            "witness_expansion_cutoff": args.witness_expansion_cutoff,
            "variables": variables,
            "space": args.space,
            "proper": args.proper,
            "spaces": spaces,
            "max_solutions": args.max_solutions,
            "capped": args.max_solutions.is_some_and(|limit| spaces >= limit),
            "wall_time_s": elapsed,
            "peak_rss_kb": peak_rss_kb(),
            "levels": stats.levels.iter().map(level_json).collect::<Vec<_>>(),
            "checks": stats.total_checks(),
            "z3_checks": stats.total_z3_checks(),
            "z3_time_ms": stats.z3_time_ms,
            "blockers": stats.total_blockers(),
            "blocker_variables": stats.total_blocker_variables(),
            "witness_applications": stats.total_witness_applications(),
            "witness_constants": stats.total_witness_constants(),
            "any_witness_arguments": stats.total_any_witness_arguments(),
            "formula_terms": stats.total_formula_terms(),
            "monotonicity_lemmas": stats.mon_lemmas,
            "monotonicity_quantified": stats.mon_quantified,
            "trap_space_specification_lemmas": stats.ts_spec_lemmas,
            "trap_space_consistency_lemmas": stats.ts_consistency_lemmas,
            "trap_space_consistency_assertions": stats.ts_consistency_assertions,
            "trap_space_quantified_specifications": stats.ts_quantified,
        }),
        Err(err) => json!({
            "status": "error",
            "case_id": args.case_id,
            "encoding": args.encoding,
            "wall_time_s": 0.0,
            "peak_rss_kb": peak_rss_kb(),
            "error": format!("{err:#}"),
        }),
    };

    let text = serde_json::to_string_pretty(&value)?;
    if let Some(path) = &args.output {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(path, text)?;
    } else {
        println!("{text}");
    }
    if value["status"] == "error" {
        std::process::exit(1);
    }
    Ok(())
}

fn level_json(level: &LevelStats) -> Value {
    json!({
        "level": level.level,
        "checks": level.checks,
        "z3_checks": level.z3_checks,
        "z3_time_ms": level.z3_time_ms,
        "spaces": level.spaces,
        "blockers": level.blockers,
        "blocker_variables": level.blocker_variables,
        "witness_applications": level.witness_applications,
        "witness_constants": level.witness_constants,
        "any_witness_arguments": level.any_witness_arguments,
        "formula_terms": level.formula_terms,
        "elapsed_ms": level.elapsed_ms,
    })
}

fn run_single_inner(
    args: &SingleArgs,
    stats: &Arc<Mutex<LogStats>>,
) -> Result<(usize, usize, f64, LogStats)> {
    let encoding = parse_encoding(&args.encoding)?;
    let (problem, _model, variables) = load_problem(&args.model)?;
    let target = parse_target(&variables, &args.target)?;
    let problem = apply_space_constraints(problem, &args.space, &target, args.proper)?;
    let options = MaximalTrapSpacesOptions {
        encoding,
        max_solutions: args.max_solutions,
        witness_expansion_cutoff: args.witness_expansion_cutoff,
        ..MaximalTrapSpacesOptions::default()
    };
    let start = Instant::now();
    let mut spaces = 0usize;
    let run = for_each_maximal_trap_space(problem, &args.space, &options, |_space| {
        spaces += 1;
        Ok(())
    });
    let elapsed = start.elapsed().as_secs_f64();
    let snapshot = stats
        .lock()
        .expect("benchmark logger lock poisoned")
        .clone();
    run?;
    Ok((variables.len(), spaces, elapsed, snapshot))
}

// ---------------------------------------------------------------------------------------------
// Case generation
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct CaseSpec {
    id: String,
    group: String,
    model: String,
    target: String,
    proper: bool,
    encodings: String,
    description: String,
}

fn generate(args: GenerateArgs) -> Result<()> {
    if args.profile != "quick" && args.profile != "full" {
        bail!("--profile must be `quick` or `full`");
    }
    if args.out_dir.exists() {
        fs::remove_dir_all(&args.out_dir)
            .with_context(|| format!("clearing {}", args.out_dir.display()))?;
    }
    fs::create_dir_all(&args.out_dir)?;

    let mut cases = Vec::new();
    let synthetic = synthetic_cases(&args.profile);
    for case in &synthetic {
        fs::write(args.out_dir.join(&case.case.model), &case.model_text)?;
    }
    cases.extend(synthetic.into_iter().map(|it| it.case));

    let bbm_dir = args.bbm_dir.filter(|_| !args.synthetic_only);
    if let Some(bbm_dir) = &bbm_dir {
        cases.extend(bbm_cases(&args.profile, &args.out_dir, bbm_dir)?);
    } else if !args.synthetic_only {
        eprintln!("warning: no --bbm-dir; only synthetic cases were generated");
    }

    let mut manifest =
        String::from("id\tgroup\tmodel\tspace\ttarget\tproper\tencodings\tdescription\n");
    for case in &cases {
        manifest.push_str(&format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            case.id,
            case.group,
            case.model,
            BENCH_SPACE,
            case.target,
            case.proper,
            case.encodings,
            case.description.replace(['\t', '\n'], " "),
        ));
    }
    fs::write(args.out_dir.join("cases.tsv"), manifest)?;
    println!(
        "Generated {} case(s) for profile `{}` in {} ({} with BBM).",
        cases.len(),
        args.profile,
        args.out_dir.display(),
        if bbm_dir.is_some() {
            "including"
        } else {
            "none"
        }
    );
    Ok(())
}

struct SyntheticFile {
    model_text: String,
    case: CaseSpec,
}

fn synthetic_case(
    id: &str,
    group: &str,
    model_text: String,
    target: String,
    proper: bool,
    encodings: &str,
    description: &str,
) -> SyntheticFile {
    SyntheticFile {
        model_text,
        case: CaseSpec {
            id: id.to_string(),
            group: group.to_string(),
            model: format!("{id}.aeon"),
            target,
            proper,
            encodings: encodings.to_string(),
            description: description.to_string(),
        },
    }
}

fn or_hub_model(groups: usize, choices: usize, concrete: bool) -> (String, String) {
    let mut names = Vec::new();
    for group in 0..groups {
        names.push(format!("h_{group}"));
        for choice in 1..=choices {
            names.push(format!("y_{group}_{choice}"));
        }
    }

    let mut lines = Vec::new();
    for group in 0..groups {
        for choice in 1..=choices {
            lines.push(format!("y_{group}_{choice} -> h_{group}"));
            lines.push(format!("y_{group}_{choice} -> y_{group}_{choice}"));
        }
        if concrete {
            let conjunction = (1..=choices)
                .map(|choice| format!("y_{group}_{choice}"))
                .collect::<Vec<_>>()
                .join(" & ");
            lines.push(format!("$h_{group}: {conjunction}"));
            for choice in 1..=choices {
                lines.push(format!("$y_{group}_{choice}: y_{group}_{choice}"));
            }
        }
    }

    if !concrete {
        // Two fixed points (all-zero and all-one) keep the problem non-trivial without
        // specifying the update functions.
        for (state, value) in [("bench_fp_zero", 0), ("bench_fp_one", 1)] {
            lines.push(format!("#! state : declare : {state}"));
            lines.push(format!("#! state : fixed_point : {state} :"));
            for name in &names {
                lines.push(format!(
                    "#! comparison : equal : `{state}/{name}` : {value} :"
                ));
            }
        }
    }

    let model = lines.join("\n") + "\n";
    let network =
        BooleanNetwork::try_from(model.as_str()).expect("generated synthetic model must parse");
    let target = network
        .variables()
        .map(|variable| {
            let name = network.get_variable_name(variable);
            if name.starts_with("h_") { '0' } else { '*' }
        })
        .collect::<String>();
    (model, target)
}

fn identity_model(n: usize) -> String {
    let mut lines = Vec::new();
    for i in 0..n {
        lines.push(format!("x_{i} -> x_{i}"));
    }
    for i in 0..n {
        lines.push(format!("$x_{i}: x_{i}"));
    }
    lines.join("\n") + "\n"
}

fn synthetic_cases(profile: &str) -> Vec<SyntheticFile> {
    let mut cases = Vec::new();
    let add_or_hub = |cases: &mut Vec<SyntheticFile>,
                      id_suffix: &str,
                      groups: usize,
                      choices: usize,
                      concrete: bool,
                      encodings: &str| {
        let (model, target) = or_hub_model(groups, choices, concrete);
        let kind = if concrete {
            "concrete"
        } else {
            "uninterpreted"
        };
        let id = format!("synthetic_{kind}_or_hub_{id_suffix}");
        let spaces = choices.pow(u32::try_from(groups).expect("group count fits in u32"));
        let description = format!(
            "{kind} OR-hub: {groups} independent groups of {choices} choices; {spaces} maximal trap spaces, {} variables",
            groups * (choices + 1)
        );
        cases.push(synthetic_case(
            &id,
            "synthetic",
            model,
            target,
            false,
            encodings,
            &description,
        ));
    };

    if profile == "quick" {
        add_or_hub(
            &mut cases,
            "2x3",
            2,
            3,
            true,
            "instantiated-eager,instantiated-lazy",
        );
        add_or_hub(&mut cases, "3x3", 3, 3, true, "instantiated-eager");
        add_or_hub(
            &mut cases,
            "2x3",
            2,
            3,
            false,
            "instantiated-eager,instantiated-lazy",
        );
        let n = 30;
        let levels = n + 1;
        cases.push(synthetic_case(
            &format!("synthetic_identity_levels_n{n}"),
            "synthetic",
            identity_model(n),
            "-".to_string(),
            true,
            "instantiated-eager,instantiated-lazy",
            &format!("identity network with {n} variables; 2*{n} maximal proper trap spaces at level 1 and {levels} levels (k = 0..={n})"),
        ));
    } else {
        add_or_hub(&mut cases, "2x3", 2, 3, true, &ALL_ENCODINGS.join(","));
        add_or_hub(&mut cases, "3x3", 3, 3, true, &ALL_ENCODINGS.join(","));
        add_or_hub(
            &mut cases,
            "3x4",
            3,
            4,
            true,
            "instantiated-eager,instantiated-lazy",
        );
        add_or_hub(
            &mut cases,
            "4x4",
            4,
            4,
            true,
            "instantiated-eager,instantiated-lazy",
        );
        add_or_hub(&mut cases, "2x3", 2, 3, false, &ALL_ENCODINGS.join(","));
        add_or_hub(
            &mut cases,
            "3x3",
            3,
            3,
            false,
            "instantiated-eager,instantiated-lazy",
        );
        add_or_hub(
            &mut cases,
            "2x6",
            2,
            6,
            false,
            "instantiated-eager,instantiated-lazy",
        );
        add_or_hub(
            &mut cases,
            "3x4",
            3,
            4,
            false,
            "instantiated-eager,instantiated-lazy",
        );
        for n in [30usize, 50] {
            let levels = n + 1;
            cases.push(synthetic_case(
                &format!("synthetic_identity_levels_n{n}"),
                "synthetic",
                identity_model(n),
                "-".to_string(),
                true,
                "instantiated-eager,instantiated-lazy",
                &format!("identity network with {n} variables; 2*{n} maximal proper trap spaces at level 1 and {levels} levels (k = 0..={n})"),
            ));
        }
    }
    cases
}

struct BbmInfo {
    id: String,
    name: String,
    variables: usize,
    model_text: String,
    network: BooleanNetwork,
    fixed_points: Vec<Vec<bool>>,
}

fn bbm_cases(profile: &str, out_dir: &Path, bbm_dir: &Path) -> Result<Vec<CaseSpec>> {
    let models_dir = bbm_dir.join("models");
    if !models_dir.is_dir() {
        bail!(
            "{} is not a BBM checkout (missing models/)",
            bbm_dir.display()
        );
    }
    let mut infos = Vec::new();
    for entry in fs::read_dir(&models_dir)? {
        let entry = entry?;
        if !entry.file_type()?.is_dir() {
            continue;
        }
        let dir = entry.path();
        let model_path = dir.join("model.aeon");
        if !model_path.is_file() {
            continue;
        }
        let model_text = match fs::read_to_string(&model_path) {
            Ok(text) => text,
            Err(_) => continue,
        };
        let Ok(network) = BooleanNetwork::try_from(model_text.as_str()) else {
            continue;
        };
        let variables = network.variables().count();
        let metadata = fs::read_to_string(dir.join("metadata.json"))
            .ok()
            .and_then(|text| serde_json::from_str::<Value>(&text).ok());
        let raw_id = metadata
            .as_ref()
            .and_then(|it| it.get("id"))
            .and_then(|it| {
                it.as_u64()
                    .map(|n| format!("{n:03}"))
                    .or_else(|| it.as_str().map(str::to_string))
            })
            .unwrap_or_else(|| {
                entry
                    .file_name()
                    .to_string_lossy()
                    .trim_start_matches("[id-")
                    .chars()
                    .take_while(|ch| ch.is_ascii_alphanumeric())
                    .collect()
            });
        let name = metadata
            .as_ref()
            .and_then(|it| it.get("name"))
            .and_then(|it| it.as_str())
            .unwrap_or("UNKNOWN")
            .to_string();
        let fixed_points = if profile == "quick" && variables > 10 {
            Vec::new()
        } else {
            find_fixed_points(&network, FIXED_POINT_LIMIT)
        };
        infos.push(BbmInfo {
            id: raw_id,
            name,
            variables,
            model_text,
            network,
            fixed_points,
        });
    }
    infos.sort_by(|a, b| a.variables.cmp(&b.variables).then(a.id.cmp(&b.id)));
    if infos.is_empty() {
        bail!("no parseable BBM models in {}", models_dir.display());
    }

    let selected: Vec<&BbmInfo> = if profile == "quick" {
        // Eight smallest models, so the quick profile stays fast and reproducible.
        infos.iter().take(8).collect()
    } else {
        infos.iter().collect()
    };

    let mut cases = Vec::new();
    for info in selected {
        let base = format!("bbm_{}", info.id);
        let concrete_file = format!("{base}_concrete.aeon");
        let concrete_text = concrete_model_text(info);
        fs::write(out_dir.join(&concrete_file), concrete_text)?;
        let encodings = "instantiated-eager,instantiated-lazy";
        cases.push(CaseSpec {
            id: format!("{base}_concrete"),
            group: "bbm-concrete".to_string(),
            model: concrete_file,
            target: "-".to_string(),
            proper: true,
            encodings: encodings.to_string(),
            description: format!(
                "BBM {} {} ({} variables), concrete model (uninterpreted free inputs fixed to 0); proper space (universal space excluded)",
                info.id, info.name, info.variables
            ),
        });

        let unknown_eligible = profile != "quick" || info.variables <= 10;
        if !unknown_eligible {
            continue;
        }
        let names = info
            .network
            .variables()
            .map(|var| info.network.get_variable_name(var).clone())
            .collect::<Vec<_>>();
        let fixed_points = if names.iter().all(|name| safe_variable_name(name)) {
            info.fixed_points.as_slice()
        } else {
            &[]
        };
        let stripped = info
            .model_text
            .lines()
            .filter(|line| !line.trim_start().starts_with('$'))
            .collect::<Vec<_>>()
            .join("\n");
        let mut derived = stripped;
        derived.push('\n');
        for (index, fixed_point) in fixed_points.iter().enumerate() {
            let state = format!("bench_fp_{index}");
            derived.push_str(&format!("#! state : declare : {state}\n"));
            derived.push_str(&format!("#! state : fixed_point : {state} :\n"));
            for (name, value) in names.iter().zip(fixed_point) {
                derived.push_str(&format!(
                    "#! comparison : equal : `{state}/{name}` : {} :\n",
                    u8::from(*value)
                ));
            }
        }
        let unknown_file = format!("{base}_unknown.aeon");
        fs::write(out_dir.join(&unknown_file), derived)?;
        let unknown_encodings = "instantiated-eager,instantiated-lazy";
        let fixed_point_note = if fixed_points.is_empty() {
            "no fixed-point annotation (none found)".to_string()
        } else {
            format!("{} fixed point(s)", fixed_points.len())
        };
        cases.push(CaseSpec {
            id: format!("{base}_unknown"),
            group: "bbm-unknown-fixed-points".to_string(),
            model: unknown_file,
            target: "-".to_string(),
            proper: true,
            encodings: unknown_encodings.to_string(),
            description: format!(
                "BBM {} {} ({} variables), unknown functions with topology and {}; proper space (universal space excluded)",
                info.id, info.name, info.variables, fixed_point_note
            ),
        });
    }
    Ok(cases)
}

/// Make a BBM model concrete by fixing every variable without a `$` update function (the
/// default "free input/source" representation) to the constant `0`. Without this, a BBM
/// `model.aeon` with free inputs describes a family of networks; fixing them makes the concrete
/// benchmark a single network and ensures it is also a valid candidate in the unknown-function
/// variant (so the unknown variant's union can include the concrete model's trap spaces).
fn concrete_model_text(info: &BbmInfo) -> String {
    let mut text = info.model_text.clone();
    if !text.ends_with('\n') {
        text.push('\n');
    }
    for variable in info.network.variables() {
        if info.network.get_update_function(variable).is_none() {
            text.push_str(&format!(
                "${}: 0\n",
                info.network.get_variable_name(variable)
            ));
        }
    }
    text
}

fn safe_variable_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '_' | '-' | '.'))
}

/// Find up to `limit` fixed points of a concrete network with Z3, deterministically.
///
/// Variables without an update function (BBM free inputs/sources) are left unconstrained, matching
/// the treatment of the concrete model by the inference problem. The solver-based search does not
/// enumerate the whole `2^n` state space, so it remains usable if the fixed-point variant is later
/// extended to larger BBM models.
///
/// Fixed points are returned in lexicographic order of the variable values (in `network.variables()`
/// order), taking the first `limit`: for each point, variables are fixed from left to right to
/// `false` whenever the constraints remain satisfiable. This makes the selected fixed points
/// independent of the solver's arbitrary model choice.
fn find_fixed_points(network: &BooleanNetwork, limit: usize) -> Vec<Vec<bool>> {
    let variables = network.variables().collect::<Vec<_>>();
    let atoms = variables
        .iter()
        .map(|var| {
            (
                *var,
                Bool::new_const(network.get_variable_name(*var).clone()),
            )
        })
        .collect::<BTreeMap<_, _>>();

    let solver = z3::Solver::new();
    for variable in &variables {
        if let Some(function) = network.get_update_function(*variable) {
            let Some(expression) = fn_update_to_z3(function, &atoms) else {
                return Vec::new();
            };
            solver.assert(atoms[variable].iff(&expression));
        } else {
            // Concrete models fix free input/source variables to constant `0`.
            solver.assert(atoms[variable].not());
        }
    }

    let mut fixed_points = Vec::new();
    while fixed_points.len() < limit {
        // No fixed point (other than the already blocked ones) remains.
        if solver.check() != z3::SatResult::Sat {
            break;
        }

        // Select the lexicographically smallest remaining fixed point by fixing each variable
        // to `false` whenever that keeps the formula satisfiable.
        let mut assumptions = Vec::with_capacity(variables.len());
        let mut state = Vec::with_capacity(variables.len());
        for variable in &variables {
            let atom = &atoms[variable];
            let mut try_false = assumptions.clone();
            try_false.push(atom.not());
            if solver.check_assumptions(&try_false) == z3::SatResult::Sat {
                assumptions.push(atom.not());
                state.push(false);
            } else {
                assumptions.push(atom.clone());
                state.push(true);
            }
        }

        let differs = variables
            .iter()
            .zip(state.iter())
            .map(|(variable, value)| atoms[variable].xor(Bool::from_bool(*value)))
            .collect::<Vec<_>>();
        fixed_points.push(state);
        solver.assert(Bool::or(&differs));
    }
    fixed_points
}

/// Encode a concrete `FnUpdate` over the given state atoms, or `None` if it contains a parameter.
fn fn_update_to_z3(function: &FnUpdate, atoms: &BTreeMap<VariableId, Bool>) -> Option<Bool> {
    match function {
        FnUpdate::Const(value) => Some(Bool::from_bool(*value)),
        FnUpdate::Var(variable) => atoms.get(variable).cloned(),
        FnUpdate::Not(inner) => Some(fn_update_to_z3(inner, atoms)?.not()),
        FnUpdate::Binary(operator, left, right) => {
            let left = fn_update_to_z3(left, atoms)?;
            let right = fn_update_to_z3(right, atoms)?;
            Some(match operator {
                BinaryOp::And => Bool::and(&[left, right]),
                BinaryOp::Or => Bool::or(&[left, right]),
                BinaryOp::Xor => left.xor(&right),
                BinaryOp::Iff => left.iff(&right),
                BinaryOp::Imp => left.implies(&right),
            })
        }
        FnUpdate::Param(_, _) => None,
    }
}

// ---------------------------------------------------------------------------------------------
// Run driver: isolated processes, timeouts, memory limits, summaries
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct Task {
    task_id: String,
    case_id: String,
    group: String,
    encoding: String,
    model: PathBuf,
    space: String,
    target: String,
    proper: bool,
}

#[derive(Clone, Debug)]
struct TaskResult {
    task: Task,
    status: String,
    wall_time_s: f64,
    peak_rss_kb: u64,
    json: Option<Value>,
    error: Option<String>,
}

#[derive(Clone, Copy)]
struct ExecutionLimits {
    timeout: Duration,
    memory_mb: u64,
    max_solutions: Option<usize>,
    witness_expansion_cutoff: usize,
    verbose: bool,
}

fn run(args: RunArgs) -> Result<()> {
    let cases_path = args.cases_dir.join("cases.tsv");
    let manifest = fs::read_to_string(&cases_path)
        .with_context(|| format!("reading manifest {}", cases_path.display()))?;
    let mut tasks = Vec::new();
    for (line_index, line) in manifest.lines().enumerate() {
        if line_index == 0 || line.trim().is_empty() {
            continue;
        }
        let fields = line.split('\t').collect::<Vec<_>>();
        if fields.len() < 8 {
            bail!(
                "malformed manifest line {}: expected 8 tab-separated fields",
                line_index + 1
            );
        }
        let encodings = fields[6]
            .split(',')
            .map(str::trim)
            .filter(|it| !it.is_empty())
            .collect::<Vec<_>>();
        for encoding in encodings {
            parse_encoding(encoding)?;
            tasks.push(Task {
                task_id: format!("{}__{}", fields[0], encoding),
                case_id: fields[0].to_string(),
                group: fields[1].to_string(),
                encoding: encoding.to_string(),
                model: args.cases_dir.join(fields[2]),
                space: fields[3].to_string(),
                target: fields[4].to_string(),
                proper: fields[5].parse().unwrap_or(false),
            });
        }
    }
    if tasks.is_empty() {
        bail!("manifest {} has no cases", cases_path.display());
    }
    fs::create_dir_all(&args.out_dir)?;
    let exe = std::env::current_exe()?;
    let run_info = format!(
        "command: {:?}\ncases: {}\ntasks: {}\ntimeout_s: {}\nmemory_mb: {}\nmax_solutions: {}\nwitness_expansion_cutoff: {}\nparallel: {}\n",
        std::env::args().collect::<Vec<_>>(),
        cases_path.display(),
        tasks.len(),
        args.timeout_s,
        args.memory_mb,
        args.max_solutions
            .map_or_else(|| "none".to_string(), |limit| limit.to_string()),
        args.witness_expansion_cutoff,
        args.parallel,
    );
    fs::write(args.out_dir.join("run_info.txt"), run_info)?;

    // Workers pop from the end, so reverse the manifest order to start with the synthetic
    // cases and the smallest BBM models.
    tasks.reverse();
    let queue = Arc::new(Mutex::new(tasks));
    let results = Arc::new(Mutex::new(Vec::<TaskResult>::new()));
    let workers = args.parallel.max(1).min(queue.lock().unwrap().len());
    let limits = ExecutionLimits {
        timeout: Duration::from_secs(args.timeout_s),
        memory_mb: args.memory_mb,
        max_solutions: args.max_solutions,
        witness_expansion_cutoff: args.witness_expansion_cutoff,
        verbose: args.verbose,
    };
    thread::scope(|scope| {
        for _ in 0..workers {
            let queue = queue.clone();
            let results = results.clone();
            let args = &args;
            let exe = &exe;
            scope.spawn(move || {
                loop {
                    let task = {
                        let mut queue = queue.lock().unwrap();
                        queue.pop()
                    };
                    let Some(task) = task else {
                        break;
                    };
                    let result_path = args.out_dir.join(format!("{}.json", task.task_id));
                    if args.resume
                        && result_path.is_file()
                        && let Ok(text) = fs::read_to_string(&result_path)
                        && let Ok(json) = serde_json::from_str::<Value>(&text)
                    {
                        let result = TaskResult {
                            status: json
                                .get("status")
                                .and_then(|it| it.as_str())
                                .unwrap_or("unknown")
                                .to_string(),
                            wall_time_s: json
                                .get("wall_time_s")
                                .and_then(|it| it.as_f64())
                                .unwrap_or(0.0),
                            peak_rss_kb: json
                                .get("peak_rss_kb")
                                .and_then(|it| it.as_u64())
                                .unwrap_or(0),
                            error: json
                                .get("error")
                                .and_then(|it| it.as_str())
                                .map(str::to_string),
                            json: Some(json),
                            task,
                        };
                        results.lock().unwrap().push(result);
                        continue;
                    }
                    let result = execute_task(exe, &task, &args.out_dir, limits);
                    results.lock().unwrap().push(result);
                }
            });
        }
    });

    let mut results = results.lock().unwrap().clone();
    results.sort_by(|a, b| a.task.task_id.cmp(&b.task.task_id));
    write_results(&args.out_dir, &results)?;
    print_summary(&results);
    Ok(())
}

fn execute_task(exe: &Path, task: &Task, out_dir: &Path, limits: ExecutionLimits) -> TaskResult {
    let json_path = out_dir.join(format!("{}.json", task.task_id));
    let log_path = out_dir.join(format!("{}.log", task.task_id));
    let _ = fs::remove_file(&json_path);
    let mut command = Command::new(exe);
    command
        .arg("single")
        .arg("--model")
        .arg(&task.model)
        .arg("--space")
        .arg(&task.space)
        .arg("--target")
        .arg(&task.target)
        .arg("--encoding")
        .arg(&task.encoding)
        .arg("--case-id")
        .arg(&task.case_id)
        .arg("--output")
        .arg(&json_path);
    if task.proper {
        command.arg("--proper");
    }
    if let Some(limit) = limits.max_solutions {
        command.arg("--max-solutions").arg(limit.to_string());
    }
    command
        .arg("--witness-expansion-cutoff")
        .arg(limits.witness_expansion_cutoff.to_string());
    if limits.verbose {
        command.arg("--verbose");
    }
    command
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::from(match File::create(&log_path) {
            Ok(file) => file,
            Err(err) => {
                return TaskResult {
                    task: task.clone(),
                    status: "error".to_string(),
                    wall_time_s: 0.0,
                    peak_rss_kb: 0,
                    json: None,
                    error: Some(format!("cannot create log file: {err}")),
                };
            }
        }));
    let started = Instant::now();
    let mut child = match command.spawn() {
        Ok(child) => child,
        Err(err) => {
            return TaskResult {
                task: task.clone(),
                status: "error".to_string(),
                wall_time_s: 0.0,
                peak_rss_kb: 0,
                json: None,
                error: Some(format!("cannot spawn child: {err}")),
            };
        }
    };
    let pid = child.id();
    let mut peak_rss_kb = 0u64;
    let limit_kb = limits.memory_mb.saturating_mul(1024);
    let outcome = loop {
        match child.try_wait() {
            Ok(Some(_status)) => break None,
            Ok(None) => {}
            Err(err) => break Some(format!("wait failed: {err}")),
        }
        if let Some(rss) = process_rss_kb(pid) {
            peak_rss_kb = peak_rss_kb.max(rss);
            if limit_kb > 0 && rss > limit_kb {
                let _ = child.kill();
                let _ = child.wait();
                let _ = fs::remove_file(&json_path);
                break Some(format!(
                    "memory limit exceeded ({rss} KiB > {limit_kb} KiB)"
                ));
            }
        }
        if started.elapsed() >= limits.timeout {
            let _ = child.kill();
            let _ = child.wait();
            let _ = fs::remove_file(&json_path);
            break Some(format!("timeout after {}s", limits.timeout.as_secs()));
        }
        thread::sleep(Duration::from_millis(20));
    };
    let wall_time_s = started.elapsed().as_secs_f64();
    if let Some(reason) = outcome {
        let status = if reason.starts_with("timeout") {
            "timeout"
        } else if reason.starts_with("memory") {
            "memory"
        } else {
            "error"
        };
        return TaskResult {
            task: task.clone(),
            status: status.to_string(),
            wall_time_s,
            peak_rss_kb,
            json: None,
            error: Some(reason),
        };
    }
    match fs::read_to_string(&json_path)
        .ok()
        .and_then(|text| serde_json::from_str::<Value>(&text).ok())
    {
        Some(json) => {
            let status = json
                .get("status")
                .and_then(|it| it.as_str())
                .unwrap_or("error")
                .to_string();
            let error = json
                .get("error")
                .and_then(|it| it.as_str())
                .map(str::to_string);
            let reported_peak = json
                .get("peak_rss_kb")
                .and_then(|it| it.as_u64())
                .unwrap_or(0);
            TaskResult {
                task: task.clone(),
                status,
                wall_time_s: json
                    .get("wall_time_s")
                    .and_then(|it| it.as_f64())
                    .unwrap_or(wall_time_s),
                peak_rss_kb: peak_rss_kb.max(reported_peak),
                json: Some(json),
                error,
            }
        }
        None => TaskResult {
            task: task.clone(),
            status: "error".to_string(),
            wall_time_s,
            peak_rss_kb,
            json: None,
            error: Some("child exited without a JSON result (see log)".to_string()),
        },
    }
}

fn process_rss_kb(pid: u32) -> Option<u64> {
    let status = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            return rest.split_whitespace().next()?.parse().ok();
        }
    }
    None
}

fn field<'a>(result: &'a TaskResult, key: &str) -> Option<&'a Value> {
    result.json.as_ref()?.get(key)
}

fn json_usize(result: &TaskResult, key: &str) -> u64 {
    field(result, key).and_then(|it| it.as_u64()).unwrap_or(0)
}

fn json_f64(result: &TaskResult, key: &str) -> f64 {
    field(result, key).and_then(|it| it.as_f64()).unwrap_or(0.0)
}

fn csv_escape(value: &str) -> String {
    if value.contains([',', '"', '\n']) {
        format!("\"{}\"", value.replace('"', "\"\""))
    } else {
        value.to_string()
    }
}

fn write_results(out_dir: &Path, results: &[TaskResult]) -> Result<()> {
    let header = [
        "task_id",
        "case_id",
        "group",
        "encoding",
        "status",
        "wall_time_s",
        "time_per_space_s",
        "peak_rss_mb",
        "variables",
        "space",
        "proper",
        "spaces",
        "max_solutions",
        "capped",
        "levels",
        "checks",
        "z3_checks",
        "z3_time_ms",
        "blockers",
        "blocker_variables",
        "witness_applications",
        "witness_constants",
        "any_witness_arguments",
        "formula_terms",
        "monotonicity_lemmas",
        "monotonicity_quantified",
        "trap_space_specification_lemmas",
        "trap_space_consistency_lemmas",
        "trap_space_consistency_assertions",
        "trap_space_quantified_specifications",
        "error",
    ];
    let mut csv = header.join(",");
    csv.push('\n');
    for result in results {
        let levels = field(result, "levels")
            .and_then(|it| it.as_array())
            .map(|it| it.len())
            .unwrap_or(0);
        let spaces = json_usize(result, "spaces");
        let time_per_space = if spaces > 0 {
            format!("{:.6}", result.wall_time_s / spaces as f64)
        } else {
            String::new()
        };
        let max_solutions = field(result, "max_solutions")
            .and_then(|it| it.as_u64())
            .map(|it| it.to_string())
            .unwrap_or_default();
        let capped = field(result, "capped")
            .and_then(|it| it.as_bool())
            .unwrap_or(false)
            .to_string();
        let row = [
            result.task.task_id.clone(),
            result.task.case_id.clone(),
            result.task.group.clone(),
            result.task.encoding.clone(),
            result.status.clone(),
            format!("{:.6}", result.wall_time_s),
            time_per_space,
            format!("{:.3}", result.peak_rss_kb as f64 / 1024.0),
            json_usize(result, "variables").to_string(),
            field(result, "space")
                .and_then(|it| it.as_str())
                .unwrap_or_default()
                .to_string(),
            field(result, "proper")
                .and_then(|it| it.as_bool())
                .unwrap_or(false)
                .to_string(),
            spaces.to_string(),
            max_solutions,
            capped,
            levels.to_string(),
            json_usize(result, "checks").to_string(),
            json_usize(result, "z3_checks").to_string(),
            format!("{:.3}", json_f64(result, "z3_time_ms")),
            json_usize(result, "blockers").to_string(),
            json_usize(result, "blocker_variables").to_string(),
            json_usize(result, "witness_applications").to_string(),
            json_usize(result, "witness_constants").to_string(),
            json_usize(result, "any_witness_arguments").to_string(),
            json_usize(result, "formula_terms").to_string(),
            json_usize(result, "monotonicity_lemmas").to_string(),
            json_usize(result, "monotonicity_quantified").to_string(),
            json_usize(result, "trap_space_specification_lemmas").to_string(),
            json_usize(result, "trap_space_consistency_lemmas").to_string(),
            json_usize(result, "trap_space_consistency_assertions").to_string(),
            json_usize(result, "trap_space_quantified_specifications").to_string(),
            result.error.clone().unwrap_or_default(),
        ];
        csv.push_str(
            &row.iter()
                .map(|it| csv_escape(it))
                .collect::<Vec<_>>()
                .join(","),
        );
        csv.push('\n');
    }
    fs::write(out_dir.join("results.csv"), csv)?;

    // Per-task per-level CSV files.
    for result in results {
        let mut text = String::from(
            "level,checks,z3_checks,z3_time_ms,spaces,blockers,blocker_variables,witness_applications,witness_constants,any_witness_arguments,formula_terms,elapsed_ms\n",
        );
        if let Some(levels) = field(result, "levels").and_then(|it| it.as_array()) {
            for level in levels {
                let cell = |key: &str| -> String {
                    level
                        .get(key)
                        .map(|it| {
                            if let Some(value) = it.as_u64() {
                                value.to_string()
                            } else if let Some(value) = it.as_f64() {
                                format!("{value:.3}")
                            } else {
                                String::new()
                            }
                        })
                        .unwrap_or_default()
                };
                text.push_str(&format!(
                    "{},{},{},{},{},{},{},{},{},{},{},{}\n",
                    cell("level"),
                    cell("checks"),
                    cell("z3_checks"),
                    cell("z3_time_ms"),
                    cell("spaces"),
                    cell("blockers"),
                    cell("blocker_variables"),
                    cell("witness_applications"),
                    cell("witness_constants"),
                    cell("any_witness_arguments"),
                    cell("formula_terms"),
                    cell("elapsed_ms"),
                ));
            }
        }
        fs::write(
            out_dir.join(format!("{}_levels.csv", result.task.task_id)),
            text,
        )?;
    }
    write_group_summary(out_dir, results)?;
    Ok(())
}

fn write_group_summary(out_dir: &Path, results: &[TaskResult]) -> Result<()> {
    let mut groups: BTreeMap<(String, String), Vec<&TaskResult>> = BTreeMap::new();
    for result in results {
        groups
            .entry((result.task.group.clone(), result.task.encoding.clone()))
            .or_default()
            .push(result);
    }
    let mut text = String::from(
        "group,encoding,count,ok,timeout,memory,error,capped,finished_time_mean_s,finished_time_median_s,time_per_space_mean_s,time_per_space_median_s,spaces_mean,spaces_median,peak_rss_max_mb,monotonicity_lemmas_mean,trap_space_specification_lemmas_mean,witness_applications_mean\n",
    );
    for ((group, encoding), items) in groups {
        let ok = items
            .iter()
            .filter(|it| it.status == "ok")
            .collect::<Vec<_>>();
        let timeout = items.iter().filter(|it| it.status == "timeout").count();
        let memory = items.iter().filter(|it| it.status == "memory").count();
        let error = items.iter().filter(|it| it.status == "error").count();
        let capped = items
            .iter()
            .filter(|it| {
                field(it, "capped")
                    .and_then(|it| it.as_bool())
                    .unwrap_or(false)
            })
            .count();
        let mut times = ok.iter().map(|it| it.wall_time_s).collect::<Vec<_>>();
        times.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        let mean = |values: &[f64]| {
            if values.is_empty() {
                0.0
            } else {
                values.iter().sum::<f64>() / values.len() as f64
            }
        };
        let median = |values: &[f64]| {
            if values.is_empty() {
                0.0
            } else if values.len() % 2 == 1 {
                values[values.len() / 2]
            } else {
                (values[values.len() / 2 - 1] + values[values.len() / 2]) / 2.0
            }
        };
        let spaces = ok
            .iter()
            .map(|it| json_usize(it, "spaces") as f64)
            .collect::<Vec<_>>();
        let mut spaces_sorted = spaces.clone();
        spaces_sorted.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        let mut time_per_space = ok
            .iter()
            .filter_map(|it| {
                let spaces = json_usize(it, "spaces");
                (spaces > 0).then_some(it.wall_time_s / spaces as f64)
            })
            .collect::<Vec<_>>();
        time_per_space.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        let peak = items.iter().map(|it| it.peak_rss_kb).max().unwrap_or(0);
        let row = [
            group,
            encoding,
            items.len().to_string(),
            ok.len().to_string(),
            timeout.to_string(),
            memory.to_string(),
            error.to_string(),
            capped.to_string(),
            format!("{:.3}", mean(&times)),
            format!("{:.3}", median(&times)),
            format!("{:.6}", mean(&time_per_space)),
            format!("{:.6}", median(&time_per_space)),
            format!("{:.1}", mean(&spaces)),
            format!("{:.1}", median(&spaces_sorted)),
            format!("{:.1}", peak as f64 / 1024.0),
            format!(
                "{:.1}",
                mean(
                    &ok.iter()
                        .map(|it| json_usize(it, "monotonicity_lemmas") as f64)
                        .collect::<Vec<_>>()
                )
            ),
            format!(
                "{:.1}",
                mean(
                    &ok.iter()
                        .map(|it| json_usize(it, "trap_space_specification_lemmas") as f64)
                        .collect::<Vec<_>>()
                )
            ),
            format!(
                "{:.1}",
                mean(
                    &ok.iter()
                        .map(|it| json_usize(it, "witness_applications") as f64)
                        .collect::<Vec<_>>()
                )
            ),
        ];
        text.push_str(
            &row.iter()
                .map(|it| csv_escape(it))
                .collect::<Vec<_>>()
                .join(","),
        );
        text.push('\n');
    }
    fs::write(out_dir.join("summary.csv"), text)?;
    Ok(())
}

fn print_summary(results: &[TaskResult]) {
    let ok = results.iter().filter(|it| it.status == "ok").count();
    let timeout = results.iter().filter(|it| it.status == "timeout").count();
    let memory = results.iter().filter(|it| it.status == "memory").count();
    let error = results.iter().filter(|it| it.status == "error").count();
    println!(
        "Finished {} task(s): {ok} ok, {timeout} timeout, {memory} memory, {error} error.",
        results.len()
    );
    println!(
        "task_id\tstatus\tencoding\ttime_s\tspaces\tz3_checks\tmon_lemmas\tts_spec_lemmas\twitness_apps"
    );
    for result in results {
        println!(
            "{}\t{}\t{}\t{:.3}\t{}\t{}\t{}\t{}\t{}",
            result.task.task_id,
            result.status,
            result.task.encoding,
            result.wall_time_s,
            json_usize(result, "spaces"),
            json_usize(result, "z3_checks"),
            json_usize(result, "monotonicity_lemmas"),
            json_usize(result, "trap_space_specification_lemmas"),
            json_usize(result, "witness_applications"),
        );
    }
}

// ---------------------------------------------------------------------------------------------
// Markdown report generation
// ---------------------------------------------------------------------------------------------

fn report(args: ReportArgs) -> Result<()> {
    let results_path = args.results_dir.join("results.csv");
    let mut reader = csv::Reader::from_path(&results_path)
        .with_context(|| format!("opening {}", results_path.display()))?;
    let headers = reader.headers()?.clone();
    let mut rows = Vec::new();
    for record in reader.records() {
        let record = record?;
        let mut row = BTreeMap::new();
        for (header, value) in headers.iter().zip(record.iter()) {
            row.insert(header.to_string(), value.to_string());
        }
        rows.push(row);
    }

    let run_info = fs::read_to_string(args.results_dir.join("run_info.txt")).unwrap_or_default();
    let config = run_info
        .lines()
        .filter_map(|line| line.split_once(':'))
        .map(|(key, value)| (key.trim(), value.trim()))
        .collect::<BTreeMap<_, _>>();
    let cfg = |key: &str| config.get(key).copied().unwrap_or("?");

    let count_status = |status: &str| {
        rows.iter()
            .filter(|row| row_str(row, "status") == status)
            .count()
    };
    let mut md = String::new();
    md.push_str("# Maximal trap space benchmark report\n\n");
    md.push_str(
        "Generated from `results.csv` and `run_info.txt` by `bench_maximal_trap_spaces report`; \
         this file records the last observed run of the internal benchmark harness (not run in CI). \
         Selected result tables (`results.csv`, `summary.csv`, `run_info.txt`) are committed under \
         `results/<run>/`; per-case JSON, logs and level CSVs are gitignored.\n\n",
    );
    md.push_str("## Run configuration\n\n");
    md.push_str(&format!(
        "- Tasks: {} (ok {}, timeout {}, memory limit {}, error {})\n",
        rows.len(),
        count_status("ok"),
        count_status("timeout"),
        count_status("memory"),
        count_status("error"),
    ));
    md.push_str(&format!(
        "- Per-case limits: timeout {} s, memory {} MiB, max solutions {}, witness expansion cutoff {}, parallel {}\n",
        cfg("timeout_s"),
        cfg("memory_mb"),
        cfg("max_solutions")
            .trim_start_matches("Some(")
            .trim_end_matches(')'),
        cfg("witness_expansion_cutoff"),
        cfg("parallel"),
    ));
    md.push_str(
        "\n`ok` means the enumeration finished (possibly at the configured solution cap; see the \
         `capped` column in the summary). `timeout` and `memory` were stopped by the per-case \
         limits. `time per trap space` is wall time divided by the number of reported spaces and \
         is blank/`-` when no spaces were reported.\n\n",
    );

    md.push_str("## Synthetic results\n\n");
    md.push_str(
        "| Case | Encoding | Status | Vars | Spaces | Time (s) | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |\n",
    );
    md.push_str("|------|----------|--------|-----:|-------:|---------:|---------------:|----------:|------------:|---------------:|--------------:|\n");
    for row in rows
        .iter()
        .filter(|row| row_str(row, "group") == "synthetic")
    {
        md.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |\n",
            row_str(row, "case_id"),
            row_str(row, "encoding"),
            row_str(row, "status"),
            row_str(row, "variables"),
            row_str(row, "spaces"),
            format_time(row),
            format_time_per_space(row),
            row_str(row, "z3_checks"),
            row_str(row, "monotonicity_lemmas"),
            row_str(row, "trap_space_specification_lemmas"),
            row_str(row, "peak_rss_mb"),
        ));
    }

    for (group, title) in [
        ("bbm-concrete", "Concrete BBM models"),
        (
            "bbm-unknown-fixed-points",
            "Unknown-function BBM models (topology + fixed points)",
        ),
    ] {
        md.push_str(&format!("\n## {title}\n\n"));
        md.push_str(
            "| Encoding | Tasks | ok | timeout | memory | error | capped | Mean time (s) | Median time (s) | Mean spaces | Mean time/space (s) | Mean mono lemmas | Mean TS spec lemmas | Max TS spec lemmas | Max RSS ok (MB) |\n",
        );
        md.push_str(
            "|----------|------:|----:|--------:|-------:|------:|-------:|--------------:|----------------:|------------:|--------------------:|-----------------:|--------------------:|--------------------:|----------------:|\n",
        );
        let mut encodings = rows
            .iter()
            .filter(|row| row_str(row, "group") == group)
            .map(|row| row_str(row, "encoding").to_string())
            .collect::<Vec<_>>();
        encodings.sort();
        encodings.dedup();
        for encoding in encodings {
            md.push_str(&summary_markdown_row(&rows, group, &encoding));
        }
    }

    md.push_str("\n## Non-timeout failures\n\n");
    let failures = rows
        .iter()
        .filter(|row| matches!(row_str(row, "status"), "memory" | "error"))
        .collect::<Vec<_>>();
    if failures.is_empty() {
        md.push_str("No memory-limit or non-timeout errors in this run.\n");
    } else {
        md.push_str("| Task | Group | Status | Error |\n|------|-------|--------|-------|\n");
        for row in failures {
            md.push_str(&format!(
                "| {} | {} | {} | {} |\n",
                row_str(row, "task_id"),
                row_str(row, "group"),
                row_str(row, "status"),
                row_str(row, "error").replace('|', "\\|"),
            ));
        }
    }

    push_top_table(
        &mut md,
        &rows,
        "Slowest successful cases (top 10)",
        |a, b| {
            b.1.wall_time
                .partial_cmp(&a.1.wall_time)
                .unwrap_or(std::cmp::Ordering::Equal)
        },
        false,
    );
    push_top_table(
        &mut md,
        &rows,
        "Highest time per trap space (successful, spaces > 0; top 10)",
        |a, b| {
            b.1.time_per_space
                .partial_cmp(&a.1.time_per_space)
                .unwrap_or(std::cmp::Ordering::Equal)
        },
        true,
    );
    push_top_table(
        &mut md,
        &rows,
        "Most reported trap spaces (successful; top 10)",
        |a, b| b.1.spaces.cmp(&a.1.spaces),
        false,
    );

    md.push_str(
        "\n## Short meta analysis\n\n\
         The tables above are generated directly from the run's `results.csv`. Concrete BBM \
         models with explicit functions complete quickly and stay output-bound, while the \
         uninterpreted-function variants generate instantiated trap-space and monotonicity lemmas. \
         Time per trap space separates genuinely expensive runs from runs that are merely \
         reporting many spaces; the per-level breakdown for each case is in the gitignored \
         `<task_id>_levels.csv` files.\n",
    );

    let text = md.trim_end().to_string() + "\n";
    if let Some(path) = &args.out {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(path, text)?;
    } else {
        print!("{text}");
    }
    Ok(())
}

fn row_str<'a>(row: &'a BTreeMap<String, String>, key: &str) -> &'a str {
    row.get(key).map(String::as_str).unwrap_or("")
}

fn row_u64(row: &BTreeMap<String, String>, key: &str) -> u64 {
    row_str(row, key).parse().unwrap_or(0)
}

fn row_f64(row: &BTreeMap<String, String>, key: &str) -> f64 {
    row_str(row, key).parse().unwrap_or(0.0)
}

fn format_time(row: &BTreeMap<String, String>) -> String {
    format!("{:.3}", row_f64(row, "wall_time_s"))
}

fn format_time_per_space(row: &BTreeMap<String, String>) -> String {
    if row_str(row, "time_per_space_s").is_empty() {
        "-".to_string()
    } else {
        format!("{:.6}", row_f64(row, "time_per_space_s"))
    }
}

fn mean(values: &[f64]) -> f64 {
    if values.is_empty() {
        0.0
    } else {
        values.iter().sum::<f64>() / values.len() as f64
    }
}

fn median(values: &[f64]) -> f64 {
    if values.is_empty() {
        0.0
    } else if values.len() % 2 == 1 {
        values[values.len() / 2]
    } else {
        (values[values.len() / 2 - 1] + values[values.len() / 2]) / 2.0
    }
}

fn pushed_sorted(mut values: Vec<f64>) -> Vec<f64> {
    values.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    values
}

fn summary_markdown_row(rows: &[BTreeMap<String, String>], group: &str, encoding: &str) -> String {
    let items = rows
        .iter()
        .filter(|row| row_str(row, "group") == group && row_str(row, "encoding") == encoding)
        .collect::<Vec<_>>();
    let ok = items
        .iter()
        .copied()
        .filter(|row| row_str(row, "status") == "ok")
        .collect::<Vec<_>>();
    let count = |status: &str| {
        items
            .iter()
            .filter(|row| row_str(row, "status") == status)
            .count()
    };
    let capped = items
        .iter()
        .filter(|row| row_str(row, "capped") == "true")
        .count();
    let times = pushed_sorted(ok.iter().map(|row| row_f64(row, "wall_time_s")).collect());
    let spaces = pushed_sorted(ok.iter().map(|row| row_u64(row, "spaces") as f64).collect());
    let time_per_space = pushed_sorted(
        ok.iter()
            .filter_map(|row| {
                let spaces = row_u64(row, "spaces");
                (spaces > 0).then_some(row_f64(row, "wall_time_s") / spaces as f64)
            })
            .collect(),
    );
    let mono = ok
        .iter()
        .map(|row| row_u64(row, "monotonicity_lemmas") as f64)
        .collect::<Vec<_>>();
    let ts_spec = ok
        .iter()
        .map(|row| row_u64(row, "trap_space_specification_lemmas") as f64)
        .collect::<Vec<_>>();
    let max_ts = ts_spec.iter().copied().fold(0.0, f64::max);
    let max_rss = ok
        .iter()
        .map(|row| row_f64(row, "peak_rss_mb"))
        .fold(0.0, f64::max);
    format!(
        "| {} | {} | {} | {} | {} | {} | {} | {:.3} | {:.3} | {:.1} | {:.6} | {:.1} | {:.1} | {:.0} | {:.1} |\n",
        encoding,
        items.len(),
        ok.len(),
        count("timeout"),
        count("memory"),
        count("error"),
        capped,
        mean(&times),
        median(&times),
        mean(&spaces),
        mean(&time_per_space),
        mean(&mono),
        mean(&ts_spec),
        max_ts,
        max_rss,
    )
}

#[derive(Clone, Copy)]
struct TopRow<'a> {
    row: &'a BTreeMap<String, String>,
    wall_time: f64,
    time_per_space: f64,
    spaces: u64,
}

fn push_top_table(
    md: &mut String,
    rows: &[BTreeMap<String, String>],
    title: &str,
    order: impl Fn(&(usize, TopRow<'_>), &(usize, TopRow<'_>)) -> std::cmp::Ordering,
    require_spaces: bool,
) {
    let mut filtered = rows
        .iter()
        .filter(|row| row_str(row, "status") == "ok")
        .filter_map(|row| {
            let spaces = row_u64(row, "spaces");
            if require_spaces && spaces == 0 {
                return None;
            }
            Some(TopRow {
                row,
                wall_time: row_f64(row, "wall_time_s"),
                time_per_space: row_f64(row, "time_per_space_s"),
                spaces,
            })
        })
        .enumerate()
        .collect::<Vec<_>>();
    filtered.sort_by(order);
    md.push_str(&format!("\n## {title}\n\n"));
    md.push_str(
        "| Task | Encoding | Time (s) | Spaces | Time/space (s) | Z3 checks | Mono lemmas | TS spec lemmas | Peak RSS (MB) |\n",
    );
    md.push_str(
        "|------|----------|---------:|-------:|---------------:|----------:|------------:|---------------:|--------------:|\n",
    );
    for (_, item) in filtered.into_iter().take(10) {
        md.push_str(&format!(
            "| {} | {} | {:.3} | {} | {} | {} | {} | {} | {} |\n",
            row_str(item.row, "case_id"),
            row_str(item.row, "encoding"),
            item.wall_time,
            item.spaces,
            format_time_per_space(item.row),
            row_str(item.row, "z3_checks"),
            row_str(item.row, "monotonicity_lemmas"),
            row_str(item.row, "trap_space_specification_lemmas"),
            row_str(item.row, "peak_rss_mb"),
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::find_fixed_points;
    use biodivine_lib_param_bn::BooleanNetwork;

    #[test]
    fn fixed_points_are_deterministic_lexicographic_prefix() -> anyhow::Result<()> {
        // Two independent self-loops have all four states as fixed points.
        let network = BooleanNetwork::try_from("a -> a\nb -> b\n$a: a\n$b: b\n")
            .map_err(anyhow::Error::msg)?;
        assert_eq!(
            find_fixed_points(&network, 2),
            vec![vec![false, false], vec![false, true]]
        );
        assert_eq!(
            find_fixed_points(&network, 10),
            vec![
                vec![false, false],
                vec![false, true],
                vec![true, false],
                vec![true, true],
            ]
        );
        Ok(())
    }
}
