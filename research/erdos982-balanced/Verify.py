import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys


FORMAL_CONJECTURES = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
REDUCTIONS = {
    'Erdos982.erdos_982.R1': '4f8e6a4f7aff4ece4e2f28b83a163e8e7b3cedb4',
    'Erdos982.erdos_982.R1.H2.R1': '1bbd8cd6c82cae812d7232cb831c564c517e7352',
    'Erdos982.erdos_982.R1.H2.R1.H1.R1': '7622023ada37b74adb4e53f78d425eea13daf5a5',
}
AUDIT = (b'\nexample : _root_.OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.H4 := '
         b'_root_.OMA.solution\n#print axioms OMA.solution\n')
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def git(repo, *argv):
    return subprocess.check_output(['git', '-C', repo, *argv])


def verify(args):
    project = args.formal_conjectures.resolve(strict=True)
    repo = args.repository.resolve(strict=True)
    source = args.source.resolve(strict=True)
    build = args.build.resolve()
    lean_bin = args.lean_bin.resolve(strict=True)
    suffix = '.exe' if os.name == 'nt' else ''
    lean = lean_bin / f'lean{suffix}'
    lake = lean_bin / f'lake{suffix}'
    for path, pin in ((project, FORMAL_CONJECTURES),
                      (project / '.lake' / 'packages' / 'mathlib', MATHLIB)):
        actual = git(path, 'rev-parse', 'HEAD').decode().strip()
        if actual != pin:
            raise SystemExit(f'Expected {pin} for {path}, found {actual}')
        print(f'{actual} {path}', flush=True)
    version = subprocess.check_output([lean, '--version']).decode().strip()
    if not re.search(r'\bversion 4\.33\.1,', version):
        raise SystemExit(f'Expected Lean 4.33.1, found {version}')
    print(version, flush=True)

    env = {**os.environ, 'PATH': str(lean_bin) + os.pathsep + os.environ['PATH']}
    env.pop('LEAN_PATH', None)
    lake_env = subprocess.check_output([lake, 'env'], cwd=project, env=env).decode('utf-8')
    lean_path = next(line.removeprefix('LEAN_PATH=') for line in lake_env.splitlines()
                     if line.startswith('LEAN_PATH='))
    env['LEAN_PATH'] = str(build) + os.pathsep + lean_path

    problem = 'FormalConjectures/ErdosProblems/982.lean'
    prerequisites = {problem: git(project, 'show', f'HEAD:{problem}')}
    for name, blob in REDUCTIONS.items():
        module = 'R_' + name.replace('.', '_')
        prerequisites[f'OMAReductions/{module}.lean'] = git(repo, 'cat-file', 'blob', blob)
    for relative, contents in prerequisites.items():
        prerequisite = build / relative
        prerequisite.parent.mkdir(parents=True, exist_ok=True)
        prerequisite.write_bytes(contents)
        subprocess.run([lean, f'--root={build}', '-o', prerequisite.with_suffix('.olean'),
                        prerequisite], cwd=project, env=env, check=True)

    original = source.read_bytes()
    print(f'SHA256 {hashlib.sha256(original).hexdigest()} {source}', flush=True)
    guarded = build / 'AuditedBalanced.lean'
    guarded.write_bytes(original + AUDIT)
    result = subprocess.run([lean, f'--root={build}', guarded], cwd=project, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.buffer.write(result.stdout)
    result.check_returncode()
    report = re.search(r"'OMA\.solution' depends on axioms: \[(.*?)\]",
                       result.stdout.decode('utf-8'), re.S)
    if not report or set(map(str.strip, report.group(1).split(','))) != AXIOMS:
        raise SystemExit('The expected three-axiom audit was missing')
    if source.read_bytes() != original:
        raise SystemExit('The source changed while Lean ran')
    print('Lean kernel and axiom audit accepted.')


if __name__ == '__main__':
    folder = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description='Recheck the balanced Erdős 982 certificate')
    parser.add_argument('--repository', required=True, type=Path)
    parser.add_argument('--formal-conjectures', required=True, type=Path)
    parser.add_argument('--lean-bin', required=True, type=Path)
    parser.add_argument('--source', type=Path, default=folder / 'BalancedCaps.lean')
    parser.add_argument('--build', type=Path, default=folder / '.verify')
    verify(parser.parse_args())
