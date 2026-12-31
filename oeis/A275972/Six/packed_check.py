"""Replay the public pivot stream with integer arithmetic using Python 3.10+.

Usage: python3 -I packed_check.py
Read the comparison hints and 84-bit counts from the sibling Lean certificate.
"""
from itertools import combinations, product
from pathlib import Path
import re
import csv

pairs = tuple(combinations(range(6), 2))
forms = set()
for signs in product((-1, 0, 1), repeat=6):
    if signs > (0,) * 6:
        forms.add(tuple(sum(signs[k:]) for k in range(6)))
bits = 84
width = 7504

def scale(z, factors):
    for k in factors:
        z -= z << (bits*k)
    return z

def solve(w, constraints, digits):
    mixed = []
    for f in constraints:
        if min(f) < 0 < max(f):
            mixed.append(f)
        elif not any(f):
            return set(), 0
    if not mixed:
        weights = set(w) - {0}
        assert len(weights) == 6-w.count(0) and max(weights) <= 122
        return weights, 1 << (bits*sum(w))

    a, b = pairs[next(digits)]
    assert w[a] and w[b]
    den, num = set(), 0
    for i, j, equal in ((a,b,False), (b,a,False), (a,b,True)):
        def bump(row):
            v = list(row)
            v[j] += v[i]
            if equal:
                v[i] = 0
            return v
        factors, z = solve(bump(w), map(bump, mixed), digits)
        num = scale(num, factors-den) + scale(z, den-factors)
        den |= factors
    return den, num

here = Path(__file__).resolve().parent
source = (here.parent / "Six.lean").read_text(encoding="utf-8")
coeffs = int(re.search(r"def initialPack.*?0x([a-fA-F0-9]+)", source)[1], 16)
words = source.split("def pivotData : Array ℕ := #[", 1)[1].split("]", 1)[0]
digits = (int(c, 16) for word in words.split(",") for c in reversed(word.strip()[2:]))
den, num = solve([6,5,4,3,2,1], forms, digits)
assert all(d == 15 for d in digits)
assert coeffs.bit_length() <= bits*width and sum(den) < width
assert (scale(coeffs, den)-num) % (1 << (bits*width)) == 0
with (here / "counts.csv").open(encoding="utf-8", newline="") as source:
    rows = list(csv.DictReader(source))
assert len(rows) == 668
for n, row in enumerate(rows):
    digit = (coeffs >> (bits*n)) % (1 << bits)
    assert int(row["n"]) == n and int(row["D6"]) == digit
print(f"Verified {width} packed coefficients, {len(den)} factors, order {sum(den)}")
print(f"All {len(rows)} direct counts agree")
