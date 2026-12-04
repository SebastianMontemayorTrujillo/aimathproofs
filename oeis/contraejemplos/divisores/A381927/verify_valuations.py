"""Independent A381927 exhaustion using truncated prime valuations."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod

LIMIT = 19_804_679_294_400
THRESHOLD = 15


def factor(n):
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            factors[p] = factors.get(p, 0) + 1
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] = 1
    return factors


def count_bound():
    constant = Fraction(1)
    for p in (2, 3, 5, 7, 11, 13):
        e = 0
        while (e + 2)**4 > p * (e + 1)**4:
            e += 1
        constant *= Fraction((e + 1)**4, p**e)
    return isqrt(isqrt(int(LIMIT * constant)))


def verify():
    bound = count_bound()
    primes = [p for p in range(2, 201) if factor(p) == {p: 1}]
    factors = [factor(d) for d in range(bound + 1)]
    fibers = defaultdict(list)
    for d in range(1, bound + 1):
        total = prod((p**(e + 1) - 1) // (p - 1) for p, e in factors[d].items())
        if total <= bound:
            fibers[total].append(d)

    @lru_cache(maxsize=None)
    def minimum(index, count):
        if count == 1:
            return 1
        return min([LIMIT + 1] + [
            primes[index]**(power - 1) * minimum(index + 1, count // power)
            for power in range(2, LIMIT.bit_length() + 1) if count % power == 0
        ])

    hits = set()
    nodes = leaves = multiples = 0
    for count, ds in sorted(fibers.items()):
        if len(ds) < THRESHOLD or minimum(0, count) > LIMIT:
            continue
        profiles = defaultdict(dict)
        for index, d in enumerate(ds):
            for p, e in factors[d].items():
                profiles[p][index] = e
        ordered = sorted(profiles, key=lambda p: -len(profiles[p]))

        def walk(j, live, base):
            nonlocal nodes, leaves, multiples
            nodes += 1
            if len(live) < THRESHOLD:
                return
            if j == len(ordered):
                leaves += 1
                multiples += LIMIT // base
                for n in range(base, LIMIT + 1, base):
                    if (prod(e + 1 for e in factor(n).values()) == count
                            and sum(n % d == 0 for d in ds) >= THRESHOLD):
                        hits.add(n)
                return
            p = ordered[j]
            exps = profiles[p]
            max_e = max(exps.get(i, 0) for i in live)
            for e in range(max_e + 1):
                if base > LIMIT:
                    break
                walk(j + 1, [i for i in live if exps.get(i, 0) <= e], base)
                base *= p

        walk(0, list(range(len(ds))), 1)

    print("Uniform tau bound:", bound)
    print("Visited nodes:", nodes, "leaves:", leaves, "multiple checks:", multiples)
    print("All qualifying integers in the closed interval:", sorted(hits))
    assert hits == {LIMIT}


if __name__ == "__main__":
    verify()
