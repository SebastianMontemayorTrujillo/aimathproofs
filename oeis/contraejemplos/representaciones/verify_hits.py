"""Independent checks for the reported counterexamples, using only integer arithmetic."""
from math import isqrt


def triangular_index(value):
    root = isqrt(8 * value + 1)
    if root * root == 8 * value + 1:
        return (root - 1) // 2
    return None


def ordinary_pentagonal_index(value):
    if value == 0:
        return 0
    root = isqrt(24 * value + 1)
    if root * root == 24 * value + 1 and root % 6 == 5:
        return (root + 1) // 6
    return None


def a270594(n):
    solutions = []
    # For |z| >= 1, z*(3*z+1)/2 >= z^2. Thus |z|^4 <= n.
    bound = isqrt(isqrt(n))
    for z in range(-bound, bound + 1):
        pent = z * (3 * z + 1) // 2
        rest = n - pent * pent
        if rest < 0:
            continue
        for s in range(1, isqrt(rest) + 1):
            t = triangular_index(rest - s * s)
            if t is not None:
                solutions.append((t, s, z))
    return solutions


def a262945(n):
    solutions = []
    for x in range(isqrt(isqrt(n)) + 1):
        for y in range(isqrt((n - x**4) // 2) + 1):
            rest = n - x**4 - 2 * y * y
            if triangular_index(rest) is not None or ordinary_pentagonal_index(rest) is not None:
                solutions.append((x, y))
    return solutions


for n, expected in (
    (66738, (22, 74, -13)),
    (67518, (355, 62, -4)),
    (77143, (374, 33, 7)),
    (131218, (507, 42, 4)),
    (183543, (604, 28, 2)),
):
    result = a270594(n)
    assert result == [expected]
    print("A270594", n, result)

for n, expected in ((254702, (21, 28)), (283457, (10, 156))):
    result = a262945(n)
    assert result == [expected]
    print("A262945", n, result)
