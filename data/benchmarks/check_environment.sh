#!/usr/bin/env bash
# Check prerequisites only.

set -euo pipefail

ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$ROOT/../.." && pwd)"
PYTHON="${PYTHON:-python3}"

usage() {
    echo "Usage: ./check_environment.sh"
    echo "Checks only; no build or download."
}

if (($#)); then
    case "$1" in
        -h|--help)
            usage
            exit 0
            ;;
        *)
            usage >&2
            exit 2
            ;;
    esac
fi

command -v "$PYTHON" >/dev/null || {
    echo "Missing Python interpreter: $PYTHON" >&2
    exit 1
}
"$PYTHON" - <<'PY'
import sys
if sys.version_info < (3, 11):
    raise SystemExit("Python 3.11 or newer is required.")
PY

if ! command -v wget >/dev/null && ! command -v curl >/dev/null; then
    echo "Missing wget or curl (required for downloading instances)." >&2
    exit 1
fi

command -v unzip >/dev/null || {
    echo "Missing unzip." >&2
    exit 1
}

if ! command -v timeout >/dev/null && ! command -v gtimeout >/dev/null; then
    echo "Missing GNU timeout (install coreutils; macOS provides it as gtimeout)." >&2
    exit 1
fi

TIME_BIN="$(type -P time || true)"
if [[ -z "$TIME_BIN" ]] || ! "$TIME_BIN" -p true >/dev/null 2>&1; then
    echo "Missing a time binary that supports -p (typically /usr/bin/time)." >&2
    exit 1
fi

command -v cargo >/dev/null || {
    echo "Missing Cargo (not needed with --binary PATH)." >&2
    exit 1
}

[[ -f "$REPO_ROOT/Cargo.toml" ]] || {
    echo "No Cargo.toml at $REPO_ROOT." >&2
    exit 1
}

echo "Environment ready."
