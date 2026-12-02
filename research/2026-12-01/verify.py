#!/usr/bin/env python3
"""Compile the research modules and check their reported axioms."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
OMA = "c7f2a728eb87b44c285b78b5a3dcface7909550a"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PI = "40049d2c1f66846a19e7300ab7c7746c369dea12"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FROBENIUS = "opg-subgroup-formed-by-elements-of-order-dividing-n"
FORESTS = "opg-negative-association-in-uniform-forests"
GROUPS = {
    "erdos101": (
        ["r:Erdos101.erdos_101.R40"],
        "H2ExtremeSlope H2AffineFanBound H2OppositeFans H2ChartMatching H2ChartMatchingExample",
    ),
    "density": (
        ["s:mse-5133875", "r:mse-5133875.R1"],
        "RotationSparsity AcceptedH1 BinomialDensity DensityOne Audit",
    ),
    "a336744": (
        ["s:oeis-a336744", "r:oeis-a336744.R1", "local:oeis-a336744.R1.H2.R1"],
        "A336744Composite A336744Prime A336744TwoDigit A336744Extension "
        "A336744Longer A336744Propagation A336744PrimeWitness A336744ZeroIntercept",
    ),
    "a275169": (
        ["s:oeis-a275169", "r:oeis-a275169.R1", "local:oeis-a275169.R1.H2.R1"],
        "PrimeNorm LocalSolubility CubeChoiceObstruction",
    ),
    "frobenius": (
        [f"s:{FROBENIUS}", f"r:{FROBENIUS}.R1", f"r:{FROBENIUS}.R1.H2.R2",
         f"local:{FROBENIUS}.R1.H2.R2.H2.R1"],
        "HallNormalCoset CheckParent A5 AlternatingRoots SimpleLeaf PSL2Roots "
        "PSL2SplitTorus PSL2Unipotents PSL2NonsplitTorus "
        "AlternatingExtension SmallAlternatingDegrees AlternatingLeaf",
    ),
    "somos": (
        ["s:oeis-a101591"],
        "SomosDivisibility SomosOdd SomosModNine SomosPowerTwo",
    ),
    "delannoy": (
        ["s:oeis-a248136", "r:oeis-a248136.R1"],
        "A248136H2",
    ),
    "a393831": (["s:oeis-a393831", "r:oeis-a393831.R1"], "Counting ProbabilityCoefficients"),
    "forests": (
        [f"s:{FORESTS}", f"r:{FORESTS}.R1", f"r:{FORESTS}.R1.H2.R1",
         f"local:{FORESTS}.R1.H2.R1.H1.R1"],
        "ThetaForests ThetaWalks ThetaGraph IsolatedCycleForests ForestTransfer "
        "BlockApplications BlockReduction MultiPathWalks MultiPathCount "
        "MultiPathCorrelation MultiPathReduction",
    ),
}
PI_MODULES = (
    "IncrementalDerivatives SymmetricPolynomials ComplexExponential CalculusOnPoly "
    "NivenPolynomials AnalyticEstimates SubsetSumPolynomial ScaledAuxiliaryPolynomial Main"
).split()


def capture(*args, cwd):
    return subprocess.check_output(args, cwd=cwd)


def require_revision(repo, expected):
    actual = capture("git", "rev-parse", "HEAD", cwd=repo).decode().strip()
    if actual != expected:
        raise SystemExit(f"{repo} is at {actual}, expected {expected}")


def compile_module(source, source_root, build, lean_env, upstream_statement=False):
    module = source.relative_to(source_root)
    output = build / module.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    print(f"Checking {module.as_posix()}", flush=True)
    run = subprocess.run(
        ["lean", f"--root={source_root}", "-o", str(output), str(source)],
        cwd=source_root, env=lean_env, check=False,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8", errors="replace",
    )
    print(run.stdout, end="", flush=True)
    if run.returncode:
        raise SystemExit(f"Lean rejected {module}")
    if not upstream_statement and re.search(r"warning: .*declaration uses .sorry.", run.stdout):
        raise SystemExit(f"Unfinished declaration in {module}")

    expected = re.findall(r"^#print axioms\b", source.read_text(encoding="utf-8"), re.M)
    reports = re.findall(
        r"'[^'\n]+' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
        run.stdout,
    )
    if len(expected) != len(reports):
        raise SystemExit(f"Incomplete axiom audit in {module}")
    for report in reports:
        unexpected = {a.strip() for a in report.split(",") if a.strip()} - AXIOMS
        if unexpected:
            raise SystemExit(f"Unexpected axioms in {module}: {', '.join(sorted(unexpected))}")
    return len(reports)


def verify_group(group, build, pinned_path, pi_checkout):
    build.mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join((str(build), pinned_path))
    inputs = build / "sources"
    inputs.mkdir()
    audit_count = 0

    prereqs, modules = GROUPS[group]
    for spec in prereqs:
        kind, problem = spec.split(":", 1)
        stem = re.sub(r"[^A-Za-z0-9]", "_", problem)
        statement = kind == "s"
        if statement:
            relative = Path("OMAStatements", f"S_{stem}.lean")
        else:
            relative = Path("OMAReductions", f"R_{stem}.lean")
        dest = inputs / relative
        dest.parent.mkdir(exist_ok=True)
        if kind == "local":
            content = (ROOT / "dependencies" / relative).read_bytes()
        else:
            folder = "statements" if statement else "reductions"
            content = capture("git", "show", f"{OMA}:{folder}/{problem}.lean", cwd=ROOT)
        dest.write_bytes(content)
        audit_count += compile_module(dest, inputs, build, env, upstream_statement=statement)

    if group == "density":
        require_revision(pi_checkout, PI)
        pi_sources = inputs / "IsTranscendentalPi"
        pi_sources.mkdir()
        for module in PI_MODULES:
            relative = f"IsTranscendentalPi/{module}.lean"
            (inputs / relative).write_bytes(capture("git", "show", f"{PI}:{relative}", cwd=pi_checkout))
        subprocess.run(
            ["git", "apply", str(ROOT / "density" / "pi-lean-4.33.1.patch")],
            cwd=inputs, check=True,
        )
        # The import graph is listed in dependency order above.
        for module in PI_MODULES:
            audit_count += compile_module(pi_sources / f"{module}.lean", inputs, build, env)

    group_sources = ROOT / group
    for module in modules.split():
        audit_count += compile_module(group_sources / f"{module}.lean", group_sources, build, env)
    print(f"{group}: {audit_count} axiom reports checked.", flush=True)
    return audit_count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal-conjectures", required=True, type=Path)
    parser.add_argument("--pi", type=Path, help="checkout of the pinned IsTranscendentalPi revision")
    parser.add_argument("--group", action="append", choices=GROUPS, help="default: check all groups")
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    pi_checkout = args.pi.resolve() if args.pi else None
    groups = args.group or list(GROUPS)
    if "density" in groups and pi_checkout is None:
        parser.error("--pi is required for the density group")
    require_revision(fc, FC)
    require_revision(fc / ".lake" / "packages" / "mathlib", MATHLIB)

    version = capture("lake", "env", "lean", "--version", cwd=fc).decode().strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise SystemExit(f"Expected Lean 4.33.1, got {version}")
    print(version, flush=True)
    pinned_path = json.loads(capture(
        "lake", "env", sys.executable, "-c",
        "import json, os; print(json.dumps(os.environ['LEAN_PATH']))", cwd=fc,
    ))
    # Lean's executable is resolved from the same Lake environment used above.
    os.environ["PATH"] = json.loads(capture(
        "lake", "env", sys.executable, "-c",
        "import json, os; print(json.dumps(os.environ['PATH']))", cwd=fc,
    ))
    with tempfile.TemporaryDirectory(prefix="lts-lean-") as folder:
        total = sum(verify_group(g, Path(folder) / g, pinned_path, pi_checkout) for g in groups)
    print(f"Checked {len(groups)} groups and {total} axiom reports.", flush=True)


if __name__ == "__main__":
    main()

