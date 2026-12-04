from math import gcd


def substrings(n):
    s = str(n)
    return {
        int(s[i:j])
        for i, digit in enumerate(s)
        if digit != "0"
        for j in range(i + 1, len(s) + 1)
    }


def count(n):
    return sum(n % d == 0 for d in substrings(n))


def minimum_exponent(p, u):
    core = u
    while (common := gcd(core, 10)) > 1:
        core //= common
    if p % core != 0:
        return None
    e = 0
    while p % u != 0:
        e += 1
        p *= 10
    return e


def affine_count(p):
    assert "0" not in str(p)
    s = str(p)
    suffixes = {int(s[i:]) for i in range(len(s))}
    thresholds = {
        u: e
        for u in sorted(substrings(p))
        if (e := minimum_exponent(p, u)) is not None
    }
    slope = len(suffixes & thresholds.keys())
    intercept = len(thresholds) - sum(thresholds[u] for u in suffixes & thresholds.keys())
    return slope, intercept, max(thresholds.values())


seeds = [
    (12, 721875, 9),
    (13, 815625, 10),
    (14, 66515625, 9),
    (15, 4921875, 11),
    (16, 2165625, 12),
    (17, 1753125, 13),
    (20, 13584375, 15),
]
assert affine_count(1125) == (4, 7, 2)
assert count(1125 * 10**3) == 19
for n, p, t in seeds:
    slope, intercept, onset = affine_count(p)
    print(n, p, t, slope, intercept, onset)
    assert t >= onset and slope*t + intercept == 5+5*n
    for j in range(16) if slope == 6 else range(1):
        m = p * 10**(t + 5*j)
        assert m < 1125 * 10**(n + 6*j)
        assert count(m) == 5 + 5*(n + 6*j)
