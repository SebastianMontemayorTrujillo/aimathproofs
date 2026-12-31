"""Replay the six-part Lean certificate with Python 3.10+.

Run python3 -I packed_check.py. Only the input boxes, instructions, references
and packed counts are read. Each numerator is recomputed from the leaves.
"""
import csv
import re
from collections import Counter
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions to verify the certificate.")

here = Path(__file__).resolve().parent
source = (here.parent / "Six.lean").read_text(encoding="utf-8")
bits, width = 84, 7504
mid = int.from_bytes(b"\x80" * 365, "little")
ones = mid // 128
mask = mid - 128

# Each block may refer only to completed blocks with the same input columns.
blocks = []
for key, box, stream, refs, depth in re.findall(
    r"^def q(\d+) : Box := ⟨(.*)⟩\n"
    r"def s\1 : ℕ := (0x[0-9a-f]+)\n"
    r"def b\1 : List \(Box × Fr\) := \[(.*)\]\n"
    r"(?:set_option .*\n)*"
    r"def g\1 : Fr := asFr \(eval% value \(replay b\1 (\d+) q\1 s\1\)\)$",
    source, re.M,
):
    assert int(key) == len(blocks)
    bank = [int(i) for i in re.findall(r"\(q(\d+),g\1\)", refs)]
    assert refs == ",".join(f"(q{i},g{i})" for i in bank)
    assert all(i < len(blocks) for i in bank)
    blocks.append((tuple(int(x, 16) for x in box.split(",")), int(stream, 16), bank, int(depth)))

root = int(re.search(r"theorem start_box : mat base forms = q(\d+)", source)[1])
assert root + 1 == len(blocks)
columns = blocks[root][0]
weights, *forms = [tuple(x - 128 for x in row)
                   for row in zip(*(c.to_bytes(365, "little") for c in columns))]
assert weights == (6, 5, 4, 3, 2, 1)
assert set(forms) == {
    tuple(sum(signs[i:]) for i in range(6))
    for signs in product((-1, 0, 1), repeat=6) if signs > (0,) * 6
}

# Keep factors (1 - R^k) with multiplicities, independently of Lean's integer gcd.
def scale(z, factors):
    for k in factors.elements():
        z -= z << (bits * k)
    return z


def combine(left, right, sign=1):
    a, x = left
    b, y = right
    return a | b, scale(x, b - a) + sign * scale(y, a - b)


def leaf(q):
    # Each biased byte has its top bit set for nonnegative entries.
    nonneg, positive = mask, 0
    for x in q:
        nonneg &= x
        positive |= x - ones
    positive &= mask
    if nonneg & ~positive:  # A forbidden equality holds identically.
        return Counter(), 0
    assert nonneg == positive, "mixed row at a terminal node"
    active = [x % 256 - 128 for x in q if x != mid]
    used = set()
    for k in active:
        assert k > 0
        step = next((k*j for j in range(1, 5) if k*j not in used), 123)
        assert step <= 122
        used.add(step)
    return Counter(active), 1 << (bits * sum(active))


visited = set()


def replay(index, q):
    expected, stream, bank, depth = blocks[index]
    assert index not in visited and q == expected
    visited.add(index)

    def take(n):
        nonlocal stream
        x = stream & ((1 << n) - 1)
        stream >>= n
        return x

    def visit(q, fuel):
        assert fuel > 0
        if not take(1):
            return leaf(q)
        w = [x % 256 - 128 for x in q]
        if not take(1):
            row = take(9)
            if row == 511:
                return replay(bank[take(9)], q)
            i = take(3)
            assert row < 364 and w[i] > 0
            shift = 8 * (row + 1)
            h = [(x >> shift) % 256 - 128 for x in q]
            assert h[i]
            c = [-x // h[i] for x in h]
            c[i] = 0
            assert any(c) and min(c) >= 0
            assert all(j == i or h[j] + c[j]*h[i] == 0 for j in range(6))
            assert all((v or not k) and v + k*w[i] <= 122 for v, k in zip(w, c))
            # Replacing the row by the weights deletes it. The other branch
            # counts exactly the solutions on the deleted equality.
            a = tuple(x + ((v - z) << shift) for x, v, z in zip(q, w, h))
            b = tuple(mid if j == i else x + c[j]*(a[i] - mid) for j, x in enumerate(a))
            return combine(visit(a, fuel-1), visit(b, fuel-1), -1)

        i, j = take(3), take(3)
        assert i != j and w[i] and w[j] and w[i] + w[j] <= 122
        a, b = list(q), list(q)
        a[j] = b[i] = q[i] + q[j] - mid
        c = a.copy()
        c[i] = mid
        ab = combine(visit(tuple(a), fuel-1), visit(tuple(b), fuel-1))
        return combine(ab, visit(tuple(c), fuel-1))

    result = visit(q, depth)
    assert stream == 0
    return result


den, num = replay(root, columns)
assert len(visited) == len(blocks)
coeffs = int(re.search(r"def initialPack : ℕ := (0x[0-9a-f]+)", source)[1], 16)
assert coeffs.bit_length() <= bits*width and width**6 < 1 << bits
assert (scale(coeffs, den) - num) % (1 << (bits*width)) == 0
with (here / "counts.csv").open(encoding="utf-8", newline="") as data:
    rows = list(csv.DictReader(data))
assert len(rows) == 668
for n, row in enumerate(rows):
    digit = (coeffs >> (bits*n)) % (1 << bits)
    assert int(row["n"]) == n and int(row["D6"]) == digit
print(f"Verified {len(visited)} linked blocks and {width} packed coefficients")
print(f"All {len(rows)} direct counts agree")
