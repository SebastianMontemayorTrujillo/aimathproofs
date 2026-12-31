"""Strict knapsack partitions by total and number of parts, through 40."""
import csv
import sys


# k parts require 2**k distinct sums in [0, n], so k <= 5 here.
counts = [[0] * 6 for _ in range(41)]


def visit(total, parts, last, sums):
    counts[total][parts] += 1
    for x in range(last + 1, 41 - total):
        shifted = sums << x
        if sums & shifted == 0:
            visit(total + x, parts + 1, x, sums | shifted)


visit(0, 0, 0, 1)
assert counts[0][0] == counts[31][5] == 1
assert [sum(counts[n]) for n in (5, 10, 20, 30, 40)] == [3, 7, 35, 116, 317]

out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["n", "a_n", "k0", "k1", "k2", "k3", "k4", "k5"])
for n, row in enumerate(counts):
    out.writerow([n, sum(row), *row])
