import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess


PINS = (
    ('', '9097e2f90e66d2f6244209cb1c07f7120d17ec53'),
    ('.lake/packages/mathlib', '0df444a360eaa60ab8c11dca51a86af692955474'),
)
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
AUDITS = {
    'MixedSemantics.lean': ('OMA.MixedCupCapCertificate.premise_sound',
                            'OMA.MixedCupCapCertificate.replay_sound'),
    'ExtremesBranch.lean': ('OMA.CupCapCertificate.anchored',),
}


def verify(args):
    source = args.source.resolve(strict=True)
    project = args.formal_conjectures.resolve(strict=True)
    lean_bin = args.lean_bin.resolve(strict=True)
    for relative, pin in PINS:
        repository = project / relative
        sha = subprocess.check_output(['git', '-C', repository, 'rev-parse', 'HEAD'], text=True)
        if sha.strip() != pin:
            raise SystemExit(f'Wrong dependency pin at {repository}')
    suffix = '.exe' if os.name == 'nt' else ''
    lean, lake = (lean_bin / f'{name}{suffix}' for name in ('lean', 'lake'))
    version = subprocess.check_output([lean, '--version'], text=True)
    if not re.search(r'\bversion 4\.33\.1,', version):
        raise SystemExit('This proof requires Lean 4.33.1')
    print(version.strip(), flush=True)
    env = {**os.environ, 'PATH': str(lean_bin) + os.pathsep + os.environ['PATH']}
    env.pop('LEAN_PATH', None)
    data = source.read_bytes()
    print(f'{source.name} SHA-256 {hashlib.sha256(data).hexdigest()}', flush=True)
    guarded = source
    if source.name == 'ExtremesBranch.lean':
        build = args.build.resolve()
        build.mkdir(parents=True, exist_ok=True)
        guarded = build / 'AuditedExtremes.lean'
        guarded.write_bytes(data + b'\n#print axioms OMA.CupCapCertificate.anchored\n')
    command = [lake, 'env', lean, '-j', '2', '-s', '32768', f'--root={guarded.parent}', guarded]
    result = subprocess.run(command, cwd=project, env=env, capture_output=True, encoding='utf-8')
    print(result.stdout, end='')
    print(result.stderr, end='')
    result.check_returncode()
    for theorem in AUDITS[source.name]:
        pattern = r"'" + re.escape(theorem) + r"' depends on axioms: \[(.*?)\]"
        report = re.search(pattern, result.stdout, re.S)
        if not report or set(map(str.strip, report.group(1).split(','))) != AXIOMS:
            raise SystemExit(f'The expected axiom audit is missing for {theorem}')
    if source.read_bytes() != data:
        raise SystemExit(f'{source} changed while Lean ran')
    print('Lean kernel and axiom audit accepted.')


if __name__ == '__main__':
    folder = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description='Check the Erdős 107 supporting Lean lemmas')
    parser.add_argument('--formal-conjectures', required=True, type=Path)
    parser.add_argument('--lean-bin', required=True, type=Path)
    parser.add_argument('--source', type=Path, default=folder / 'MixedSemantics.lean')
    parser.add_argument('--build', type=Path, default=folder / '.verify-extremes')
    verify(parser.parse_args())
