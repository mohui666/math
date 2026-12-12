"""Exact cross-checks for the cup/cap rank reduction, Python 3 standard library."""

from itertools import combinations
from math import comb
from random import Random


def turn(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def signs(points):
    sign = {}
    for i, j, l in combinations(range(len(points)), 3):
        det = turn(points[i], points[j], points[l])
        assert det, (i, j, l)
        sign[i, j, l] = det > 0
    for ind in combinations(range(len(points)), 4):
        bits = [sign[t] for t in combinations(ind, 3)]
        assert sum(a != b for a, b in zip(bits, bits[1:])) <= 1
    return sign


def anchored(col, m):
    """Longest monochromatic chains, in edges, by start and final edge."""
    f = {}
    mx = {}
    for i in range(m):
        for j in range(i+1, m):
            for s in (False, True):
                f[s, i, i, j] = 1
                for a in range(i):
                    f[s, a, i, j] = max(
                        (f[s, a, u, i] + 1 for u in range(a, i)
                         if col[u, i, j] == s and f[s, a, u, i]), default=0)
                mx[s, i, j] = max(f[s, a, i, j] for a in range(i+1))
    for i, j, l in combinations(range(m), 3):
        s = col[i, j, l]
        for a in range(i+1):
            t = f[s, a, i, j]
            assert t == 0 or t < f[s, a, j, l]
        assert mx[s, i, j] < mx[s, j, l]
    best = max((sum(max(f[s, a, i, j] for i in range(a, j))
                    for s in (False, True)) for a, j in combinations(range(m), 2)), default=m)
    return best, mx


def codes(mx, m):
    seen = set()
    for j in range(m):
        p, q = (max((mx[s, i, j] for i in range(j)), default=0) for s in (True, False))
        word = frozenset(a + max(mx[False, i, j]-1 for i in range(j)
                                 if p-a <= mx[True, i, j]) for a in range(p))
        assert len(word) == p and word not in seen
        assert not word or max(word) == p + q - 2
        seen.add(word)
    return seen


def join(left, right):
    """Translate right so every cross-slope exceeds both internal slope sets."""
    dx = left[-1][0] + 1 - right[0][0]
    steep = 1 + max((abs(p[1]-q[1]) for block in (left, right)
                     for p, q in combinations(block, 2)), default=0)
    dy = (max(y for x, y in left) - min(y for x, y in right)
          + steep * (right[-1][0] + dx - left[0][0]))
    return left + [(x + dx, y + dy) for x, y in right]


def block(a, b):
    if not a or not b:
        return [(0, 0)]
    return join(block(a-1, b), block(a, b-1))


def sharp(k):
    """Erdős–Szekeres blocks, dropping the last singleton for the fan."""
    x = block(0, k)
    for i in range(1, k):
        x = join(x, block(i, k-i))
        assert len(x) == sum(comb(k, t) for t in range(i+1))
    return x


def hull_size(points):
    def half(seq):
        h = []
        for p in seq:
            while len(h) >= 2 and turn(h[-2], h[-1], p) < 0:
                h.pop()
            h.append(p)
        return len(h) - 1
    ordered = sorted(points)
    return half(ordered) + half(reversed(ordered))


def brute(points):
    for size in range(len(points), 2, -1):
        if any(hull_size(t) == size for t in combinations(points, size)):
            return size
    return min(2, len(points))


def main():
    for k in range(2, 7):
        x = sharp(k)
        m = len(x)
        assert m == 2**k - 1
        best, mx = anchored(signs(x), m)
        words = codes(mx, m)
        assert words == {frozenset(c) for r in range(k) for c in combinations(range(k), r)}
        assert best <= k + 1
        print(f'k={k}  vertices={m}  proper words={len(words)}  largest polygon={best}')
    rng = Random(107)
    runs = 0
    for n in range(4, 11):
        for _ in range(64):
            pts = [(i, rng.randrange(-10**12, 10**12)) for i in range(n)]
            best, mx = anchored(signs(pts), n)
            codes(mx, n)
            assert brute(pts) == best
            runs += 1
    print(f'Independent convex hull comparison passed on {runs} integer sets.')


if __name__ == '__main__':
    main()
