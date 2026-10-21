"""Download and unpack benchmark instances."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

from config import CACHE_DIR, ROOT, Suite, load_experiments

ZIP_MAGIC = (b"PK\x03\x04", b"PK\x05\x06", b"PK\x07\x08")


def suite_ready(suite: Suite) -> bool:
    return suite.dir.is_dir() and any(suite.dir.glob("*.aeon"))


def count_aeon(directory: Path) -> int:
    if not directory.is_dir():
        return 0
    return sum(1 for path in directory.iterdir() if path.suffix == ".aeon")


def _download_command(url: str, dest: Path) -> list[str]:
    if shutil.which("wget"):
        return ["wget", "-c", "-O", str(dest), url]
    if shutil.which("curl"):
        return ["curl", "-L", "-C", "-", "-o", str(dest), url]
    raise SystemExit("Missing wget or curl.")


def download(url: str, dest: Path) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    tmp = dest.with_name(dest.name + ".part")
    print(f"Downloading {url}")
    print(f"  -> {dest}")
    completed = subprocess.run(_download_command(url, tmp))
    if completed.returncode != 0:
        raise SystemExit(f"Download failed with exit code {completed.returncode}")

    with tmp.open("rb") as handle:
        magic = handle.read(4)
    if magic not in ZIP_MAGIC:
        tmp.unlink(missing_ok=True)
        raise SystemExit(f"Download is not a zip (magic={magic!r}).")
    tmp.replace(dest)


def _aeon_dirs(root: Path) -> list[Path]:
    found: list[Path] = []
    for directory in [root, *root.rglob("*")]:
        if directory.is_dir() and any(child.suffix == ".aeon" for child in directory.iterdir() if child.is_file()):
            found.append(directory)
    return found


def unpack_zip(zip_path: Path, dest_dir: Path) -> None:
    """Extract a zip so the directory that contains `.aeon` files is dest_dir."""
    if dest_dir.exists():
        shutil.rmtree(dest_dir)
    dest_dir.mkdir(parents=True)
    print(f"Unpacking {zip_path.name} -> {dest_dir}")
    completed = subprocess.run(["unzip", "-q", "-d", str(dest_dir), str(zip_path)])
    if completed.returncode != 0:
        raise SystemExit(f"unzip failed with exit code {completed.returncode}")

    candidates = _aeon_dirs(dest_dir)
    if not candidates:
        raise SystemExit(f"No .aeon files found inside {zip_path}")
    named = [path for path in candidates if path.name == dest_dir.name]
    source = max(named or candidates, key=count_aeon)
    if source != dest_dir:
        kept = dest_dir.with_name(dest_dir.name + ".unpack")
        source.rename(kept)
        shutil.rmtree(dest_dir)
        kept.rename(dest_dir)
    print(f"  found {count_aeon(dest_dir)} instances")


def prepare_suite(suite: Suite) -> None:
    if suite_ready(suite):
        print(f"[skip] {suite.id}: {count_aeon(suite.dir)} instances already in {suite.dir.relative_to(ROOT)}")
        return

    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    if not suite.zip_path.is_file():
        download(suite.url, suite.zip_path)
    else:
        print(f"[cache] using {suite.zip_path.relative_to(ROOT)}")

    unpack_zip(suite.zip_path, suite.dir)
    if not suite_ready(suite):
        raise SystemExit(f"Prepare failed: {suite.dir} still has no .aeon files")
    print(f"[ok] {suite.id}: {count_aeon(suite.dir)} instances in {suite.dir.relative_to(ROOT)}")


def prepare_experiment(experiment_id: str, suite_ids: list[str] | None = None) -> None:
    experiments = load_experiments()
    if experiment_id not in experiments:
        known = ", ".join(sorted(experiments)) or "(none)"
        raise SystemExit(f"Unknown experiment {experiment_id!r}. Known: {known}")
    experiment = experiments[experiment_id]
    selected = experiment.suites
    if suite_ids:
        wanted = set(suite_ids)
        selected = [suite for suite in experiment.suites if suite.id in wanted]
        missing = wanted - {suite.id for suite in selected}
        if missing:
            raise SystemExit(f"Unknown suite(s) for {experiment_id}: {', '.join(sorted(missing))}")
    print(f"Preparing experiment {experiment_id!r} ({experiment.description})")
    for suite in selected:
        prepare_suite(suite)
