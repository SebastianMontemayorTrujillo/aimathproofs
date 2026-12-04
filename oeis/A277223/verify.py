"""Independently check the two isolated witnesses by decimal enumeration."""


def digit_sum(number):
    return sum(map(int, str(number)))


for multiplier, product, digits in (
    (7, 10**152 + 5 * 10**149 + 1, 155),
    (11, 3 * 10**80 + 8, 83),
):
    number, remainder = divmod(product, multiplier)
    assert remainder == 0
    # The inequality propagates to any larger digit bound. For k > 9*d,
    # use e = (k-1)//9 >= d to conclude number*k < 10**e and s(number*k) < k.
    assert number * 9 * (digits + 1) < 10**digits
    solutions = [k for k in range(1, 9 * digits + 1) if digit_sum(number * k) == k]
    assert solutions and max(solutions) == multiplier
    print(f"All positive solutions up to {9 * digits}: {solutions}")
