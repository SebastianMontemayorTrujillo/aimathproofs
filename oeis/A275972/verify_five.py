"""Exact five-part estimate for OEIS A275972 (Left to Solve R1.H3.R1.H1).

The period and degree bounds used for interpolation are proved in README.md.
All coordinates, orbit weights and polynomial coefficients use exact arithmetic.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm

I = range(5)


def primitive(v):
    d = gcd(*v)
    if not d:
        return v
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x // d for x in v)


# Nontrivial subset-sum collisions after cancelling common parts.
H = sorted({primitive(v) for v in product((-1, 0, 1), repeat=5) if min(v) < 0 < max(v)})
PERMS = [[H.index(primitive(tuple(h[i] for i in p))) for h in H] for p in permutations(I)]
UNITS = [tuple(int(i == j) for i in I) for j in I]


def eliminate(v, j, row):
    if not v[j]:
        return v
    return primitive(tuple(row[j] * x - v[j] * y for x, y in zip(v, row)))


def reduce_row(v, basis):
    for j, row in basis:
        v = eliminate(v, j, row)
    return v


def extend(basis, v):
    """Reduced rows with positive pivots, normalized over the integers."""
    v = reduce_row(v, basis)
    if not any(v):
        return basis
    j = next(i for i in I if v[i])
    return tuple(sorted([(i, eliminate(row, j, v)) for i, row in basis] + [(j, v)]))


def rays(basis):
    """One-dimensional intersections with coordinate faces in the closed orthant."""
    result = set()
    for fixed in combinations(I, 4 - len(basis)):
        rows = basis
        for i in fixed:
            rows = extend(rows, UNITS[i])
        if len(rows) != 4:
            continue
        free, = set(I) - {j for j, _ in rows}
        x = [0] * 5
        x[free] = lcm(*(row[j] for j, row in rows))
        for j, row in rows:
            x[j] = -row[free] * (x[free] // row[j])
        if min(x) >= 0:
            result.add(primitive(x))
    return result


def flats():
    """Yield one representative per orbit, its signed weight and an even period."""
    previous = {}
    level = {()}
    for rank in I:
        seen = set()
        following = set()
        for basis in level:
            reductions = [reduce_row(h, basis) for h in H]
            closed = frozenset(i for i, row in enumerate(reductions) if not any(row))
            if closed in seen:
                continue
            orbit = {frozenset(p[i] for i in closed) for p in PERMS}
            seen.update(orbit)
            edges = rays(basis)
            if not all(any(x[i] for x in edges) for i in I):
                continue
            mu = -sum(w for s, w in previous.items() if s < closed) if rank else 1
            previous.update(dict.fromkeys(orbit, mu))
            period = lcm(2, *(sum(x) for x in edges))
            yield basis, mu * len(orbit), period
            if rank < 4:
                following.update(extend(basis, v) for v in set(reductions) if any(v))
        level = following


def counts(basis, limit):
    """All labelled positive integer points of each sum up to limit on one flat."""
    free = sorted(set(I) - {j for j, _ in basis})
    result = [0] * (limit + 1)
    # Partial sums encode the positive values assigned to the free coordinates.
    for sums in combinations(range(1, limit + 1), len(free)):
        values = [a - b for a, b in zip(sums, (0,) + sums)]
        total = sums[-1]
        for j, row in basis:
            num = -sum(row[k] * x for k, x in zip(free, values))
            if num <= 0 or num % row[j]:
                break
            total += num // row[j]
        else:
            if total <= limit:
                result[total] += 1
    return result


def interpolate(r, p, values):
    """Newton interpolation at r, r+p, ... in ascending powers of x."""
    result = [0] * len(values)
    basis = [1]
    for i in range(len(values)):
        for j, b in enumerate(basis):
            result[j] += values[0] * b
        values = [b - a for a, b in zip(values, values[1:])]
        x = r + i * p
        basis = [Fraction(b - x * a, (i+1) * p) for a, b in zip(basis + [0], [0] + basis)]
    return result


def verify():
    assert len(H) == 90
    # Coefficients in ascending powers of x = n - 81, even then odd.
    targets = [[18600000, 1350000, 36700, 443, 2], [24100000, 1660000, 42400, 478, 2]]
    groups = {}
    orbits = [0] * 5
    for rows, weight, p in flats():
        orbits[len(rows)] += 1
        d = 5 - len(rows)
        c = counts(rows, p * d)
        # 48 = 5760 / 5!. Combine small periods before bounding the coefficients.
        q = 24 if 24 % p == 0 else p
        if q not in groups:
            groups[q] = [[0] * 5 for _ in range(q)]
        for r in range(1, p + 1):
            values = [48 * weight * c[n] for n in range(r, p*d + 1, p)]
            polynomial = interpolate(r - 81, p, values)
            for i in range(r % p, q, p):
                for j, coefficient in enumerate(polynomial):
                    groups[q][i][j] += coefficient
    assert orbits == [1, 6, 38, 139, 113]
    for parity, target in enumerate(targets):
        for op in (min, max):
            bounds = [sum(op(row[j] for row in table[parity::2]) for table in groups.values())
                      for j in range(5)]
            error = [z - a for z, a in zip(bounds, target)]
            print('n mod 2 =', parity, op.__name__, 'error coefficients:', *error)
            assert all(abs(z) <= b for z, b in zip(error, [1600000, 29000, 280, 0, 0]))

    initial = []
    for n in range(82):
        x = n - 81
        total = sum(sum(a * x**j for j, a in enumerate(table[n % p]))
                    for p, table in groups.items()) if n else 0
        assert total % 5760 == 0
        initial.append(int(total // 5760))
    return initial


def direct():
    """Independent enumeration of sorted five-part sets up to total 81."""
    counts = [0] * 82

    def visit(left, total, last, sums):
        if not left:
            counts[total] += 1
            return
        for x in range(last + 1, (81 - total) // left + 1):
            shifted = sums << x
            if not (sums & shifted):
                visit(left - 1, total + x, x, sums | shifted)

    visit(5, 0, 0, 1)
    return counts


if __name__ == '__main__':
    initial = verify()
    assert initial == direct()
    for n in range(2, 81, 2):
        assert initial[n] <= min(initial[n-1], initial[n+1])
        assert (initial[n] < initial[n-1]) == (n >= 34)
        assert (initial[n] < initial[n+1]) == (n >= 30)
    print("297 orbits; D5(0..81) matches direct enumeration; D5(81) =", initial[81])
