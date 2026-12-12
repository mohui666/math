"""Independently replay the seven-bit refutation embedded in BlockDifferences.lean.

Uses ordinary sets of signed literals. No SAT solver or Lean installation is
required. Positions 0..5 are the prescribed pairs and position 6 is a tail.
"""
from itertools import product
from pathlib import Path
import re


def inputs():
    clauses = set()
    for k in range(3):
        for prefix in range(1 << (2 * k)):
            for colors in product(range(4), repeat=5 - 2 * k):
                b = prefix
                u = 1 << (2 * k)
                v = 2 << (2 * k)
                for i, color in enumerate(colors, 2 * k + 2):
                    if color == 1:
                        b |= 1 << i
                    elif color == 2:
                        u |= 1 << i
                    elif color == 3:
                        v |= 1 << i
                for sign in (1, -1):
                    clauses.add(square(sign, b, u, v))
    assert len(clauses) == 2688
    clauses.update([frozenset([64]), frozenset([-128]), frozenset([-1, -65])])
    return clauses


def square(sign, b, u, v):
    return frozenset(sign * (t + 1) for t in (b, b | u, b | v, b | u | v))


def decode(a, b):
    return frozenset(sign * (i + 1) for sign, bits in [(1, a), (-1, b)]
                     for i in range(bits.bit_length()) if bits >> i & 1)


def verify():
    src = Path(__file__).resolve().parents[2] / "lean" / "Proofs" / "BlockDifferences.lean"
    text = src.read_text(encoding="utf-8").split("theorem endpoint (", 1)[1]
    body, end = text.split("  exact impossible ", 1)
    final = end.split()[0]
    allowed, used, derived = inputs(), set(), {}
    resolutions = 0

    def atom(clause):
        assert clause in allowed
        used.add(clause)
        return clause

    def parse(tokens):
        nonlocal resolutions
        name = next(tokens)
        if name in derived:
            return derived[name]
        if name == "topbit":
            return atom(frozenset([64]))
        if name == "endbit":
            return atom(frozenset([-128]))
        assert name == "("
        op = next(tokens)
        if op in ("pos", "neg"):
            assert next(tokens) == "h"
            k, b, u, v = [int(next(tokens)) for _ in range(4)]
            assert 0 <= k < 3 and max(b, u, v) < 128
            assert not ((b & u) | (b & v) | (u & v))
            assert u & -u == 1 << (2 * k) and v & -v == 2 << (2 * k)
            assert next(tokens) == "rfl"
            out = atom(square(1 if op == "pos" else -1, b, u, v))
        elif op == "ends":
            assert next(tokens) == "hn"
            out = atom(frozenset([-1, -65]))
        else:
            assert op == "res", op
            i = int(next(tokens)) + 1
            left, right = parse(tokens), parse(tokens)
            assert i in left and -i in right
            out = (left - {i}) | (right - {-i})
            resolutions += 1
        assert next(tokens) == ")"
        return out

    line = re.compile(r"  have (s[0-9]+) := weaken \(e:=(\w+)\) \(f:=(\w+)\)\n    (.*) rfl")
    for match in line.finditer(body):
        key, a, b, term = match.groups()
        assert key not in derived
        tokens = iter(re.findall(r"\w+|[()]", term))
        clause = parse(tokens)
        assert next(tokens, None) is None
        target = decode(int(a, 0), int(b, 0))
        assert clause <= target, key
        derived[key] = target
    assert derived[final] == frozenset()
    assert (len(used), len(derived), resolutions) == (939, 579, 5121)
    print(f"{len(allowed)} input clauses, {len(used)} used, "
          f"{len(derived)} derived, {resolutions} resolutions, empty clause verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
