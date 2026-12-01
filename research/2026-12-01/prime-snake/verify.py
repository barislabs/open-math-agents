"""Rebuild the prime-snake research and audit the axioms reported by Lean."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
PNT = "55270df807213fc3584523d09e0311d7dc073ff5"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
# Exact Git blobs from OMA commit 58685e05a041a442ff9746a4ca0836d1478060b6.
OMA_INPUTS = {
    "OMAStatements/S_mo_322491": "ac0547db0068cbfb694a7c3b7c2fe2460524f57d",
    "OMAReductions/R_mo_322491_R1": "3bf8874bdcf1f106771da203d2be44933f8e8a17",
}
GROUPS = {
    "h1": ("LogRelativeGaps", "PrimeSnakeH1", "PrimeSnakeMediumPNT"),
    "h2": ("PrimeSnakeAbel", "PrimeSnakeComparison", "PrimeSnakeExactTarget"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                    r"does not depend on any axioms)$", re.M)


def verify_checkout(directory, revision):
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory).decode().strip()
    if actual != revision:
        raise SystemExit(f"{directory}: expected {revision}, found {actual}")


def compile_module(lean, module, source_root, build, env):
    relative = Path(module + ".lean")
    source = source_root / relative
    output = build / relative.with_suffix(".olean")
    output.parent.mkdir(exist_ok=True)
    print(f"{relative.as_posix()}  {hashlib.sha256(source.read_bytes()).hexdigest()}", flush=True)
    run = subprocess.run(
        [lean, f"--root={source_root}", "-o", str(output), str(relative)],
        cwd=source_root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8", errors="strict",
    )
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    if module in OMA_INPUTS:
        return 0
    if "declaration uses `sorry`" in run.stdout:
        raise SystemExit(f"Unfinished declaration in {module}")
    expected = re.findall(r"^#print axioms (\S+)$", source.read_text(encoding="utf-8"), re.M)
    reports = REPORT.findall(run.stdout)
    if not expected or len(reports) != len(expected):
        raise SystemExit(f"Incomplete axiom audit in {module}")
    for short_name, (name, report) in zip(expected, reports):
        axioms = {a.strip() for a in report.split(",") if a.strip()}
        if name != short_name and not name.endswith("." + short_name):
            raise SystemExit(f"Expected an audit of {short_name}, found {name}")
        if axioms - ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name}: {axioms - ALLOWED}")
    return len(reports)


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True, type=Path,
                        help="pinned PrimeNumberTheoremAnd checkout, or a Mathlib Lake project for H2 alone")
    parser.add_argument("--oma", type=Path, default=ROOT,
                        help="Git checkout containing both OMA input blobs (default: this repository)")
    parser.add_argument("--part", choices=GROUPS, help="check just H1 or H2 (default: both)")
    args = parser.parse_args()
    groups = [args.part] if args.part else list(GROUPS)
    project = args.project.resolve()
    lake_env = os.environ.copy()
    lake_env.pop("LEAN_PATH", None)
    if "h1" in groups:
        verify_checkout(project, PNT)
        subprocess.run(["lake", "build", "PrimeNumberTheoremAnd.MediumPNT"],
                       cwd=project, env=lake_env, check=True)
    verify_checkout(project / ".lake" / "packages" / "mathlib", MATHLIB)
    # Resolve the executable and search path selected by Lake in this particular project.
    probe = "import json,os,shutil; print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"
    lean, search = json.loads(subprocess.check_output(
        ["lake", "env", sys.executable, "-c", probe], cwd=project, env=lake_env))
    paths = [str((project / path).resolve()) for path in search.split(os.pathsep) if path]
    version = subprocess.check_output([lean, "--version"], cwd=project).decode().strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise SystemExit(f"Expected Lean 4.33.1, found {version}")
    print(version, flush=True)
    print(f"Mathlib {MATHLIB}", flush=True)
    if "h1" in groups:
        print(f"PrimeNumberTheoremAnd {PNT}", flush=True)
    with tempfile.TemporaryDirectory(prefix="prime-snake-") as temporary:
        build = Path(temporary)
        env = dict(lake_env, LEAN_PATH=os.pathsep.join([str(build), *paths]))
        for module, blob in OMA_INPUTS.items():
            dest = build / (module + ".lean")
            dest.parent.mkdir()
            dest.write_bytes(subprocess.check_output(["git", "cat-file", "blob", blob], cwd=args.oma))
            compile_module(lean, module, build, build, env)
        count = sum(compile_module(lean, module, ROOT, build, env)
                    for group in groups for module in GROUPS[group])
    print(f"Passed {count} axiom reports.")


if __name__ == "__main__":
    main()
