"""Unary reachability encoding of the finite fan obstruction (no third-party modules)."""

import argparse
from itertools import combinations
from pathlib import Path


def write_fan(k, m, out):
    ids = {}
    clauses = []

    def symbol(*name):
        if name not in ids:
            ids[name] = len(ids) + 1
        return ids[name]

    def add(*xs):
        clauses.append(xs)

    vertices = range(m)
    for t in combinations(vertices, 3):
        symbol('turn', *t)
    for quad in combinations(vertices, 4):
        packet = [symbol('turn', *t) for t in combinations(quad, 3)]
        # Every subsequence of length three avoids alternating signs.
        for a, b, c in combinations(packet, 3):
            add(a, -b, c)
            add(-a, b, -c)

    for s in [True, False]:
        ceiling = k - int(s)
        for a, j in combinations(vertices, 2):
            for i in range(a+1, j):
                gate = symbol('turn', a, i, j)
                start = -gate if s else gate
                if ceiling < 2:
                    add(start)
                else:
                    add(start, symbol('path', s, a, i, j, 2))
                for r in range(2, min(ceiling, i-a+1)+1):
                    v = symbol('path', s, a, i, j, r)
                    add(-v, symbol('span', s, a, j, r))
                    if r > 2:
                        add(-v, symbol('path', s, a, i, j, r-1))
                    for l in range(j+1, m):
                        gate = symbol('turn', i, j, l)
                        inactive = -gate if s else gate
                        if r == ceiling:
                            add(inactive, -v)
                        else:
                            add(inactive, -v, symbol('path', s, a, j, l, r+1))
    for a, j in combinations(vertices, 2):
        for r in range(2, k):
            t = k+2-r
            if max(r, t) <= j-a:
                add(-symbol('span', True, a, j, r), -symbol('span', False, a, j, t))

    with out.open('w', encoding='ascii', newline='\n') as file:
        file.write(f'p cnf {len(ids)} {len(clauses)}\n')
        for clause in clauses:
            file.write(' '.join(map(str, clause)) + ' 0\n')
    print(f'k={k} m={m} variables={len(ids)} clauses={len(clauses)}')
    return ids, clauses


def check_sharp(k, ids, clauses):
    """Evaluate every clause on the lower example, with exact integer determinants."""
    from check import sharp, signs, anchored
    points = sharp(k)
    col = signs(points)
    m = len(points)
    best, mx = anchored(col, m)
    assert best < k+2 and max(v for (s, _, _), v in mx.items() if s) < k
    paths = set()
    spans = set()
    for a, i, j in combinations(range(m), 3):
        s = col[a, i, j]
        paths.add((s, a, i, j, 2))
        spans.add((s, a, j, 2))
        for s in (True, False):
            for t in range(2, k+1):
                if (s, a, i, j, t) not in paths:
                    continue
                for l in range(j+1, m):
                    if col[i, j, l] == s:
                        assert t+1 <= k-int(s)
                        for r in range(2, t+2):
                            paths.add((s, a, j, l, r))
                            spans.add((s, a, l, r))
    model = set()
    for key, var in ids.items():
        if key[0] == 'turn':
            bit = col[key[1:]]
        elif key[0] == 'path':
            bit = key[1:] in paths
        else:
            bit = key[1:] in spans
        model.add(var if bit else -var)
    assert all(any(v in model for v in c) for c in clauses)
    print('All clauses hold on the explicit one-below-threshold witness.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, choices=range(2, 6))
    parser.add_argument('output', type=Path)
    parser.add_argument('--sharp', action='store_true', help='one fewer vertex, verify a model')
    args = parser.parse_args()
    ids, clauses = write_fan(args.k, 2**args.k-int(args.sharp), args.output)
    if args.sharp:
        check_sharp(args.k, ids, clauses)


if __name__ == '__main__':
    main()
