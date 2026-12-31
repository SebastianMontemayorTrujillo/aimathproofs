"""Exact bounds for A275972 with six parts, following @Value-DD, note 733239.
https://lefttosolve.com/api/desk/board?problem=oeis-a275972&since=0

For n = n0 + 12*j the output certifies a lower bound on
720*scale*(D6(n+delta) - D6(n)) in the basis binom(j,i).
The degree bounds for S1 and S2 come from Ehrhart reciprocity.
"""
import csv
from fractions import Fraction
from math import comb, lcm
import sys


def rows(path, header):
    with open(path, encoding="utf-8", newline="") as src:
        data = csv.reader(src)
        assert next(data) == header.split(",")
        return [tuple(map(int, row)) for row in data]


def newton(values, degree):
    coefficients = []
    for _ in range(degree + 1):
        coefficients.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    assert values and not any(values)
    return coefficients


def evaluate(coefficients, j):
    return sum(c * comb(j, i) for i, c in enumerate(coefficients))


samples = rows("samples.csv", "n,T,S1,S2")
assert [n for n, *_ in samples] == list(range(1, 73))
assert all(t == comb(n - 1, 5) for n, t, _, _ in samples)
s1 = [newton([row[2] for row in samples[r::2]], 4) for r in range(2)]
s2 = [newton([row[3] for row in samples[r::12]], 3) for r in range(12)]


def truncated(n):
    k = n - 1
    return comb(k, 5) - evaluate(s1[k % 2], k // 2) + evaluate(s2[k % 12], k // 12)


hist = rows("histogram.csv", "D,g,h,o,count")
assert sum(c for _, _, _, _, c in hist) == 1_301_290
assert all(d == g*h and g % o == 0 and min(g, h, o, c) > 0 for d, g, h, o, c in hist)
scale = lcm(*(2*h for _, _, h, o, _ in hist if o % 2))


assert 60480 % scale == 0


def error(m):
    # Only the odd neighbor needs an upper bound. Keep orders 5 and 7
    # unconditionally so that the eligible terms are constant modulo 12.
    assert m % 2 == 1
    return sum(c * (scale // (2*h)) * (m-6+d) * (m-6+2*d)
               for d, _, h, o, c in hist if o % 2 and (o % 3 or m % 3 == 0))


# Convert the step-12 Newton expansion to the monomial basis used in Lean.
def monomials(f, start, degree):
    values = [f(start+12*j) for j in range(degree+2)]
    result = [0]*(degree+1)
    basis = [Fraction(1)]
    for i, coeff in enumerate(newton(values, degree)):
        for j, a in enumerate(basis):
            result[j] += coeff*a
        # binom((x-start)/12, i+1) from binom((x-start)/12, i).
        basis = [(a-(start+12*i)*b)/(12*(i+1))
                 for a, b in zip([0]+basis, basis+[0])]
    assert all(c.denominator == 1 for c in result)
    return list(map(int, reversed(result)))


with open("bounds.csv", "w", encoding="utf-8", newline="") as dest:
    bounds = csv.writer(dest, lineterminator="\n")
    bounds.writerow("residue,scale,p5,p4,p3,p2,p1,p0,e2,e1,e0".split(","))
    for r in range(12):
        p = monomials(lambda n: 60480*truncated(n), r or 12, 5)
        e = monomials(lambda n: (60480//scale)*error(n), r+12, 2) if r % 2 else [""]*3
        bounds.writerow([r, 60480, *p, *e])


out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow("n0,delta,scale,d0,d1,d2,d3,d4".split(","))
for n0 in range(666, 678, 2):
    for delta in (-1, 1):
        # The two degree-five terms in the difference have equal leading coefficient.
        bounds = [scale * (truncated(n+delta) - truncated(n)) - error(n+delta)
                  for n in range(n0, n0 + 12*6, 12)]
        coeffs = newton(bounds, 4)
        assert coeffs[0] > 0 and min(coeffs) >= 0
        out.writerow([n0, delta, scale, *coeffs])
