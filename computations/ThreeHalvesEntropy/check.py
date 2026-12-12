"""Reproduce finite examples for ThreeHalvesEntropy. Standard library only.

Run with python3 check.py. Words and residues are exact integers. Phases and
entropy are computed in floating point and do not enter the Lean proof.
"""
from cmath import exp
from collections import Counter
from math import fsum, log, pi

WIDTHS = (2, 4, 6, 7, 8, 9, 10)
SAMPLES = (8192, 32768, 131072)
FREQUENCIES = ((1, 0), (3, 0), (5, 0), (1, 1), (5, 2))
TOL = 1e-10


def phase(numerator, denominator):
    return exp((2j * pi) * ((numerator % denominator) / denominator))


def check_window(k, n, cells, sums):
    m = 1 << k
    a, b = Counter(), Counter()
    for w, count in cells.items():
        a[w // m] += count
        b[w % m] += count
    assert sum(a.values()) == sum(b.values()) == n
    deficit = fsum(c * log(m * c / n) for c in a.values()) / (n * k)
    info = fsum(c * log(n * c / (a[w // m] * b[w % m]))
                for w, c in cells.items()) / (n * k)
    assert min(deficit, info) >= -TOL
    joint = fsum(c * log(m * c / b[w % m]) for w, c in cells.items()) / (n * k)
    assert abs(deficit + info - joint) <= TOL
    radius = (2 * max(0.0, joint)) ** 0.5
    print(f"{n:6} {k:2} {deficit:.8f} {info:.8f}", end="")
    for (h, s), raw in sums.items():
        restricted = 0j
        # The first s columns need only the unit bound. In later
        # columns the word w gives the midpoint (2*w+1)/(2*m).
        for j in range(s, k):
            p, d = h * 3**(j - s), m << (j + 2)
            column = sum(c * phase(p * (2*w + 1), d) for w, c in cells.items())
            restricted += column
        error = (pi * (h / 3**s) * (3 / 4)**k + s) / k + (k + 1) / n
        assert abs(restricted) / (n * k) <= radius + TOL
        assert abs(k * raw - restricted) / (n * k) <= error + TOL
        assert abs(raw) / n <= radius + error + TOL
        if (h, s) == (3, 0):
            print(f" {abs(raw)/n:.8f} {abs(restricted)/(n*k):.8f} {radius+error:.8f}")


def main():
    tables = {k: Counter() for k in WIDTHS}
    sums = {f: 0j for f in FREQUENCIES}
    top = max(WIDTHS)
    # Store only the last powers needed to cancel ternary denominators.
    powers = [1]
    depth = max(s for _, s in FREQUENCIES)
    denominator = 1
    print("     N  k  deficit/k  info/k     |S_3|/N   grid mean  bound")
    for i in range(max(SAMPLES)):
        num = 3 * powers[0]
        mask = denominator - 1
        w = (num >> (i - top) if i >= top else num << (top - i)) & ((1 << (2 * top)) - 1)
        for k, table in tables.items():
            v = (w >> (top - k)) & ((1 << (2 * k)) - 1)
            if i < 64:
                assert v == ((1 << k) * 3**(i + 1) // 2**i) % (4**k)
            table[v] += 1
        # Cancel the power of three before taking a residue, except for
        # the finitely many initial terms i < s.
        for h, s in FREQUENCIES:
            if i >= s:
                part = (powers[s] * h) & mask
                sums[h, s] += exp((2j * pi) * (part / denominator))
            else:
                sums[h, s] += phase(h * powers[0], denominator * 3**s)
        if i + 1 in SAMPLES:
            for k in WIDTHS:
                check_window(k, i + 1, tables[k], sums)
        powers = [num] + powers[:depth]
        denominator *= 2
    print(f"Passed {len(WIDTHS) * len(SAMPLES) * len(FREQUENCIES)} finite comparisons.")


if __name__ == "__main__":
    main()
