import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import subprocess


def literal(points, positive):
    a, b, c = points
    variable = 1 + 256 * a + 16 * b + c
    return variable if positive else -variable


def roots(case):
    yield (literal((6, 7, 8), True),)
    if case == 'extremes':
        yield (literal((7, 8, 9), True),)
        for start in (0, 11):
            yield tuple(literal((i, i + 1, i + 2), True) for i in range(start, start + 3))
    else:
        yield (literal((6, 7, 9), True),)
        yield (literal((7, 8, 9), False),)
    labels = range(16)
    for a, b, c, d in combinations(labels, 4):
        packet = ((a, b, c), (a, b, d), (a, c, d), (b, c, d))
        for skip in range(4):
            i, j, k = packet[:skip] + packet[skip + 1:]
            for flip in (False, True):
                yield (literal(i, not flip), literal(j, flip), literal(k, not flip))
    for a, b, c, d, e in combinations(labels, 5):
        yield tuple(literal(p, False) for p in ((a, b, c), (b, c, d), (c, d, e)))
    for a, b, c, d, e, f in combinations(labels, 6):
        yield tuple(literal(p, True) for p in ((a, b, c), (b, c, d), (c, d, e), (d, e, f)))
    for a, b in combinations(labels, 2):
        interior = range(a + 1, b)
        pairs = tuple(combinations(interior, 2))
        for x, y in pairs:
            for u, v in pairs:
                if (x, y) != (u, v):
                    yield (literal((a, x, y), False), literal((x, y, b), False),
                           literal((a, u, v), True), literal((u, v, b), True))
        for x in interior:
            for u, v, w in combinations(interior, 3):
                yield (literal((a, x, b), False), literal((a, u, v), True),
                       literal((u, v, w), True), literal((v, w, b), True))


def read_lrat(trace):
    inferred = {}
    with trace.open(encoding='ascii') as stream:
        for line in stream:
            tokens = line.split()
            if len(tokens) < 3 or tokens[1] == 'd':
                continue
            index, *words = map(int, tokens)
            separator = words.index(0)
            clause, hints = words[:separator], words[separator + 1:-1]
            if index in inferred or words[-1] != 0:
                raise ValueError(f'Malformed LRAT line {index}')
            inferred[index] = (clause, hints)
            if not clause:
                return inferred, index
    raise ValueError('No empty clause in trace')


def check_rup(database, index, clause, hints):
    falsified = set(clause)
    for hint in hints:
        if not 0 < hint < index or hint not in database:
            raise ValueError(f'Invalid ordered RUP hint {hint} at {index}')
        remainder = [literal for literal in database[hint] if literal not in falsified]
        if not remainder:
            return
        if len(remainder) != 1:
            raise ValueError(f'Nonunit clause {hint} at {index}')
        falsified.add(-remainder[0])
    raise ValueError(f'No conflict at {index}')


def replay(clauses, trace):
    inferred, terminal = read_lrat(trace)
    needed = {terminal}
    stack = [terminal]
    while stack:
        index = stack.pop()
        if index in inferred:
            for hint in inferred[index][1]:
                if hint not in needed:
                    stack.append(hint)
                    needed.add(hint)
    roots_used = needed - inferred.keys()
    if any(not 1 <= index <= len(clauses) for index in roots_used):
        raise ValueError('The trace references a clause outside the input')
    database = {index: clauses[index - 1] for index in roots_used}
    rows = sorted(needed & inferred.keys())
    for index in rows:
        clause, hints = inferred[index]
        if index <= len(clauses):
            raise ValueError(f'Learned clause {index} overlaps the input')
        check_rup(database, index, clause, hints)
        database[index] = clause
    print(f'{len(clauses):,} inputs, {len(roots_used):,} used roots, '
          f'{len(rows):,} checked RUP rows to empty clause {terminal}')


def solve(case, solver, folder):
    folder.mkdir(parents=True, exist_ok=True)
    cnf = folder / f'{case}.cnf'
    trace = cnf.with_suffix('.lrat')
    clauses = list(roots(case))
    with cnf.open('w', encoding='ascii', newline='\n') as stream:
        print(f'p cnf 4096 {len(clauses)}', file=stream)
        for clause in clauses:
            print(*clause, 0, file=stream)
    result = subprocess.run([solver, '-q', '--lrat', '--no-binary', '--plain', cnf, trace])
    if result.returncode != 20:
        raise SystemExit(f'CaDiCaL did not return UNSAT (exit {result.returncode})')
    replay(clauses, trace)
    for path in (cnf, trace):
        with path.open('rb') as stream:
            print(f'{path.name} SHA-256 {sha256(stream.read()).hexdigest()}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='Reproduce and check an external cup-cap refutation')
    parser.add_argument('case', choices=('extremes', 'mixed'))
    parser.add_argument('--solver', type=Path, required=True)
    parser.add_argument('--output', type=Path, default=Path('replay-output'))
    args = parser.parse_args()
    solve(args.case, args.solver.resolve(strict=True), args.output.resolve())
