#!/usr/bin/env bash
# Run the internal maximal-trap-space benchmarks.
#
# Usage:
#   scripts/benchmark_maximal_trap_spaces.sh [quick|full] [OPTIONS]
#
# Options:
#   --bbm-dir PATH       Use an existing Biodivine Boolean Models checkout (default:
#                        data/benchmarks/maximal-trap-spaces/.cache/biodivine-boolean-models,
#                        cloned on first use).
#   --synthetic-only     Skip BBM models (no clone/download needed).
#   --timeout SECONDS    Per-case wall-clock timeout (default: 60).
#   --memory-mb MiB      Per-case resident-memory limit (default: 4096).
#   --max-solutions N    Limit enumerated trap spaces per case (default: 100000; empty = no cap).
#   --witness-expansion-cutoff N
#                        Expand ¬TrapSpace boxes with at most N non-monotonic `*` regulators
#                        to extreme points (default: 5; monotone regulators use one worst-case
#                        value; 0 still expands boxes without non-monotonic `*` regulators).
#   --parallel N         Concurrent case processes (default: min(nproc, 4/8)).
#   --verbose            Keep the solver INFO log of each case in `<task_id>.log`.
#
# This is not run in CI. See data/benchmarks/maximal-trap-spaces/README.md.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PROFILE="quick"
BBM_DIR="${BBM_DIR:-}"
SYNTHETIC_ONLY=0
TIMEOUT=""
MEMORY_MB=4096
MAX_SOLUTIONS=100000
WITNESS_CUTOFF=5
PARALLEL=""
VERBOSE=0

usage() {
    sed -n '2,19p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        quick|full)
            PROFILE="$1"
            shift
            ;;
        --bbm-dir)
            BBM_DIR="$2"
            shift 2
            ;;
        --synthetic-only)
            SYNTHETIC_ONLY=1
            shift
            ;;
        --timeout)
            TIMEOUT="$2"
            shift 2
            ;;
        --memory-mb)
            MEMORY_MB="$2"
            shift 2
            ;;
        --max-solutions)
            MAX_SOLUTIONS="$2"
            shift 2
            ;;
        --witness-expansion-cutoff)
            WITNESS_CUTOFF="$2"
            shift 2
            ;;
        --parallel)
            PARALLEL="$2"
            shift 2
            ;;
        --verbose)
            VERBOSE=1
            shift
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "Unknown argument: $1" >&2
            usage >&2
            exit 2
            ;;
    esac
done

if [[ -z "$TIMEOUT" ]]; then
    TIMEOUT=60
fi
if [[ -z "$PARALLEL" ]]; then
    NPROC="$(nproc 2>/dev/null || echo 4)"
    if [[ "$PROFILE" == "quick" ]]; then
        PARALLEL=$(( NPROC < 4 ? NPROC : 4 ))
    else
        PARALLEL=$(( NPROC < 8 ? NPROC : 8 ))
    fi
fi

if [[ "$SYNTHETIC_ONLY" -eq 0 && -z "$BBM_DIR" ]]; then
    BBM_DIR="$ROOT/data/benchmarks/maximal-trap-spaces/.cache/biodivine-boolean-models"
fi
if [[ "$SYNTHETIC_ONLY" -eq 0 && ! -d "$BBM_DIR/models" ]]; then
    echo "Fetching Biodivine Boolean Models into $BBM_DIR ..."
    mkdir -p "$(dirname "$BBM_DIR")"
    git clone --depth 1 https://github.com/sybila/biodivine-boolean-models.git "$BBM_DIR"
fi

# Some minimal containers ship libstdc++.so.6 without the `libstdc++.so` development symlink
# that the Rust linker asks for. Point LIBRARY_PATH at a temporary symlink when needed.
if [[ -z "${LIBRARY_PATH:-}" ]] && ! gcc -print-file-name=libstdc++.so 2>/dev/null | grep -q '/'; then
    LIBSTDCXX="$(find /usr/lib /usr/local/lib -name 'libstdc++.so.6' 2>/dev/null | head -n 1 || true)"
    if [[ -n "$LIBSTDCXX" ]]; then
        mkdir -p "$ROOT/target/bench-lib"
        ln -sf "$LIBSTDCXX" "$ROOT/target/bench-lib/libstdc++.so"
        export LIBRARY_PATH="$ROOT/target/bench-lib"
    fi
fi

echo "Building bench_maximal_trap_spaces..."
cargo build --release --bin bench_maximal_trap_spaces --manifest-path "$ROOT/Cargo.toml"
BIN="$ROOT/target/release/bench_maximal_trap_spaces"

CASES_ROOT="$ROOT/data/benchmarks/maximal-trap-spaces/cases"
RESULTS_ROOT="$ROOT/data/benchmarks/maximal-trap-spaces/results"
CASES_DIR="$CASES_ROOT/$PROFILE"
STAMP="$(date -u +%Y%m%d-%H%M%S)"
RESULTS_DIR="$RESULTS_ROOT/${PROFILE}_${STAMP}"
mkdir -p "$RESULTS_ROOT"

GEN_ARGS=(generate --profile "$PROFILE" --out-dir "$CASES_DIR")
if [[ "$SYNTHETIC_ONLY" -eq 1 ]]; then
    GEN_ARGS+=(--synthetic-only)
else
    GEN_ARGS+=(--bbm-dir "$BBM_DIR")
fi
"$BIN" "${GEN_ARGS[@]}"

RUN_ARGS=(
    run
    --cases-dir "$CASES_DIR"
    --out-dir "$RESULTS_DIR"
    --timeout-s "$TIMEOUT"
    --memory-mb "$MEMORY_MB"
    --parallel "$PARALLEL"
)
if [[ -n "$MAX_SOLUTIONS" ]]; then
    RUN_ARGS+=(--max-solutions "$MAX_SOLUTIONS")
fi
RUN_ARGS+=(--witness-expansion-cutoff "$WITNESS_CUTOFF")
if [[ "$VERBOSE" -eq 1 ]]; then
    RUN_ARGS+=(--verbose)
fi
"$BIN" "${RUN_ARGS[@]}"

"$BIN" report --results-dir "$RESULTS_DIR" --out "$RESULTS_DIR/REPORT.md"

echo
echo "Results directory: $RESULTS_DIR"
echo "Summary:           $RESULTS_DIR/summary.csv"
echo "Per-case results:  $RESULTS_DIR/results.csv"
echo "Generated report:  $RESULTS_DIR/REPORT.md"
