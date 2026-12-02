#!/usr/bin/env python3
"""Compile the selected Erdős 101 archive and check every named axiom report."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(\S+)", re.M)


def git_revision(directory):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True).strip()


def verify_module(module, expected, build, environment):
    result = subprocess.run(
        ["lean", f"--root={ROOT}", "-o", build / Path(module).with_suffix(".olean"), ROOT / module],
        cwd=ROOT, env=environment, encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    output = result.stdout
    if result.returncode or re.search(r"declaration uses ['`]sorry['`]", output):
        raise SystemExit(f"Lean rejected {module}.\n{output}")
    reports = AXIOM_REPORT.findall(output)
    if len(reports) != len(expected) or any(
        name != claimed and not name.endswith(f".{claimed}")
        for (name, _), claimed in zip(reports, expected)
    ):
        raise SystemExit(f"Missing or unexpected axiom reports in {module}.\n{output}")
    for name, dependencies in reports:
        used = {item.strip() for item in dependencies.split(",") if item.strip()}
        if used - AXIOMS:
            raise SystemExit(f"Unexpected axioms for {name}: {sorted(used - AXIOMS)}")
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal-conjectures", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    project = args.formal_conjectures.resolve(strict=True)
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if git_revision(project) != FC or git_revision(project / ".lake/packages/mathlib") != MATHLIB:
        raise SystemExit("The Formal Conjectures or Mathlib revision differs from the pin.")
    environment = dict(os.environ, PYTHONUTF8="1")
    version = subprocess.check_output(
        ["lake", "env", "lean", "--version"], cwd=project, env=environment, text=True
    ).strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise SystemExit(f"Unexpected toolchain: {version}")
    print(version, flush=True)
    manifest = json.loads((ROOT / "historical-modules.json").read_text(encoding="utf-8-sig"))
    by_module = {Path(source).stem: source for source in manifest}
    if len(by_module) != len(manifest):
        raise SystemExit("Duplicate module names in historical-modules.json.")
    imports = {
        source: [by_module[dependency] for dependency in IMPORT.findall(
            (ROOT / source).read_text(encoding="utf-8-sig")) if dependency in by_module]
        for source in manifest
    }
    graph = TopologicalSorter(imports)
    graph.prepare()

    with tempfile.TemporaryDirectory(prefix="erdos101-lean-") as folder:
        build = Path(folder)
        environment["LEAN_PATH"] = folder
        lake_environment = json.loads(subprocess.check_output(
            ["lake", "env", sys.executable, "-c",
             "import json, os; print(json.dumps({k: os.environ[k] for k in ('PATH', 'LEAN_PATH')}))"],
            cwd=project, env=environment, text=True,
        ))
        environment.update(lake_environment)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            pending = {}
            while graph.is_active():
                for module in graph.get_ready():
                    future = pool.submit(verify_module, module, manifest[module], build, environment)
                    pending[future] = module
                completed, _ = wait(pending, return_when=FIRST_COMPLETED)
                for future in completed:
                    module = pending.pop(future)
                    output = future.result()
                    print(f"Checked {module}", flush=True)
                    print(output, end="", flush=True)
                    graph.done(module)
    print(f"Verified {len(manifest)} modules and {sum(map(len, manifest.values()))} axiom reports.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    main()
