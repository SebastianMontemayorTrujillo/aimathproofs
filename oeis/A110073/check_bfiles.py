from pathlib import Path
from subprocess import check_output
import sys


def rows(path):
    return [int(line.split()[1]) for line in Path(path).read_text().splitlines()
            if line.strip() and not line.startswith("#")]


def factor(numbers):
    output = check_output(["factor", *(str(n) for n in sorted(set(numbers)))], text=True)
    return {int(n): tuple(map(int, f.split()))
            for n, f in (line.split(":") for line in output.splitlines())}


def sigma(factors):
    result = 1
    for p in set(factors):
        result *= (p ** (factors.count(p) + 1) - 1) // (p - 1)
    return result


def totient(n, factors):
    for p in set(factors):
        n -= n // p
    return n


def check_original(data):
    qmax = data[-1] // 10
    prime = bytearray(b"\x01") * (qmax + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, int(qmax ** 0.5) + 1):
        if prime[p]:
            prime[p*p::p] = b"\x00" * ((qmax - p*p) // p + 1)
    expected = [1, 2, 4, 10, 76]
    expected.extend(80 * p + 10 for p in range(3, (qmax - 1) // 8 + 1, 2)
                    if prime[p] and prime[8*p + 1])
    assert data == expected
    print(f"A110073 rows={len(data)} end={data[-1]} agrees with conjectured list")


def check_deficient_perfect(data):
    facts = factor(data)
    candidates = []
    for b in data:
        D = 2*b - sigma(facts[b])
        assert D > 0 and b % D == 0
        d = 2 * (b // D - 1)
        if d:
            candidates.append((b, D, d, totient(b, facts[b])))
    facts = factor(x for _, _, d, C in candidates for x in (C, d))
    hits = [(b, d) for b, D, d, C in candidates
            if totient(C*d, facts[C] + facts[d]) == D*d]
    print(f"A271816 rows={len(data)} end={data[-1]} families={hits}")


check_original(rows(sys.argv[1]))
check_deficient_perfect(rows(sys.argv[2]))
