#!/usr/bin/env python3
"""Check the Lean modules and their axiom reports in the Erdős 101 package."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(
    r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)


def git_revision(directory):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal-conjectures", required=True, type=Path)
    args = parser.parse_args()
    project = args.formal_conjectures.resolve(strict=True)
    if git_revision(project) != FC or git_revision(project / ".lake/packages/mathlib") != MATHLIB:
        raise SystemExit("The Formal Conjectures or Mathlib revision differs from the pin.")
    environment = dict(os.environ, PYTHONUTF8="1")
    version = subprocess.check_output(
        ["lake", "env", "lean", "--version"], cwd=project, env=environment, text=True
    ).strip()
    if not version.startswith("Lean (version 4.33.1,"):
        raise SystemExit(f"Unexpected toolchain: {version}")
    print(version, flush=True)

    manifest = json.loads((ROOT / "modules.json").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="erdos101-lean-") as folder:
        build = Path(folder)
        environment["LEAN_PATH"] = folder
        for module, expected in manifest.items():
            result = subprocess.run(
                ["lake", "env", "lean", f"--root={ROOT}", "-o", build / Path(module).with_suffix(".olean"),
                 ROOT / module], cwd=project, env=environment, encoding="utf-8", capture_output=True,
            )
            output = result.stdout + result.stderr
            print(output, end="", flush=True)
            if result.returncode or re.search(r"declaration uses ['`]sorry['`]", output):
                raise SystemExit(f"Lean rejected {module}.")
            reports = AXIOM_REPORT.findall(output)
            if len(reports) != len(expected) or any(
                name != claimed_name and not name.endswith(f".{claimed_name}")
                for (name, _), claimed_name in zip(reports, expected)
            ):
                raise SystemExit(f"Missing or unexpected axiom reports in {module}.")
            for name, dependencies in reports:
                used = {item.strip() for item in dependencies.split(",") if item.strip()}
                if used - AXIOMS:
                    raise SystemExit(f"Unexpected axioms for {name}: {sorted(used - AXIOMS)}")
    print(f"Verified {len(manifest)} modules and {sum(map(len, manifest.values()))} axiom reports.")


if __name__ == "__main__":
    main()
