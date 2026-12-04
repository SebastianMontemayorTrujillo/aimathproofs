"""Exact search for the first k with at least fifteen qualifying divisors."""
from collections import defaultdict
from math import isqrt, lcm, prod

LIMIT = 19_804_679_294_400
THRESHOLD = 15
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)


def attainable_counts():
    counts = set()
    assert prod(PRIMES) > LIMIT

    def extend(value, count, index, max_exponent):
        counts.add(count)
        for exponent in range(1, max_exponent + 1):
            value *= PRIMES[index]
            if value > LIMIT:
                break
            extend(value, count * (exponent + 1), index + 1, exponent)

    extend(1, 1, 0, LIMIT.bit_length() - 1)
    return counts


def divisor_count(n):
    result, prime = 1, 2
    while prime * prime <= n:
        exponent = 0
        while n % prime == 0:
            n //= prime
            exponent += 1
        result *= exponent + 1
        prime = 3 if prime == 2 else prime + 2
    return result * (2 if n > 1 else 1)


def divisor_pairs(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d * d != n:
                yield n // d


def sigma_fibers(counts):
    largest = max(counts)
    sums = [0] * (largest + 1)
    for divisor in range(1, largest + 1):
        for multiple in range(divisor, largest + 1, divisor):
            sums[multiple] += divisor
    fibers = defaultdict(list)
    for d in range(1, largest + 1):
        if sums[d] in counts:
            fibers[sums[d]].append(d)
    return fibers


def least_witness_search():
    counts = attainable_counts()
    print("Attainable divisor counts:", len(counts), "maximum:", max(counts))
    hits = set()
    candidate_fibers = 0
    for count, ds in sigma_fibers(counts).items():
        if len(ds) < THRESHOLD:
            continue
        candidate_fibers += 1
        # Compute the LCMs of every subset whose LCM is within the bound.
        lcms = {1}
        for d in ds:
            extensions = {lcm(previous, d) for previous in lcms}
            lcms.update(x for x in extensions if x <= LIMIT)
        for base in lcms:
            if sum(base % d == 0 for d in ds) < THRESHOLD:
                continue
            for n in range(base, LIMIT + 1, base):
                if divisor_count(n) == count:
                    hits.add(n)
    print("Fibers with at least", THRESHOLD, "members:", candidate_fibers)
    return sorted(hits)


if __name__ == "__main__":
    hits = least_witness_search()
    print("All qualifying integers in the closed interval:", hits)
    assert hits == [LIMIT]
    # Direct independent witness check using divisor pairs for both functions.
    tau = sum(1 for _ in divisor_pairs(LIMIT))
    good = [d for d in range(1, tau + 1)
            if LIMIT % d == 0 and sum(divisor_pairs(d)) == tau]
    print("Divisor-pair enumeration yields tau =", tau)
    print("Exactly", len(good), "qualifying divisors:", good)
    assert tau == 8064 and len(good) == 16
