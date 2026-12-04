import sys
from math import ceil

def ds(n):
    return sum(str(n).encode('ascii')) - 48 * len(str(n))

def variants(k, digit_limit, third):
    powers = [10**i for i in range(digit_limit)]
    for d in range(2, digit_limit + 1):
        for a in range(1, min(10, k)):
            for b in range(1, min(10, k-a+1)):
                c = k-a-b
                if c == 0:
                    yield d, a*powers[d-1]+b
                elif third and c <= 9:
                    for power in powers[1:d-1]:
                        yield d, a*powers[d-1]+c*power+b

def tester(p, dmax, third):
    for d, m in variants(p, dmax, third):
        n, r = divmod(m, p)
        if r or n%10 == 0 or ds(2*m) == 2*p:
            continue
        # If j is a solution, 9 divides (n-1)*j. A strict negative defect
        # at any multiplier persists on that residue class modulo p.
        if n%9 != 1:
            continue
        bound_digits = d+3
        assert n * (9*(bound_digits+1)) < 10**bound_digits
        for k in range(p+1, 9*bound_digits+1):
            if k%p and ds(n*k) == k:
                break
        else:
            print(p,d,n,m,flush=True)

if __name__ == '__main__':
    tester(int(sys.argv[1]), int(sys.argv[2]), bool(int(sys.argv[3])))
