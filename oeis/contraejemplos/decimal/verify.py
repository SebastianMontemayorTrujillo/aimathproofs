"""Check every periodic case of Wu's Conjecture 2 counterexample by string concatenation."""
from math import gcd

n = 3638760318991
period = 24
modulus = 10 * int("1" * period)
divisors = []
assert len(str(n)) == 13 and n % 3 == 1 and n % 11 == 6
for digit in "123456789":
    for length in range(1, period + 1):
        outer = digit * length
        value = int(outer + str(n) + outer)
        g = gcd(value, modulus)
        assert 1 < g < n and value % g == 0
        longer = digit * (length + period)
        assert int(longer + str(n) + longer) % modulus == value % modulus
        divisors.append(g)
print(f"{len(divisors)} cases; gcd range {min(divisors)}..{max(divisors)}")
