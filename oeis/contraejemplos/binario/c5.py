from functools import cache
from math import factorial
from itertools import permutations
@cache
def stir(n,k):
 if n==0:return int(k==0)
 if k<0:return 0
 return (n-1)*stir(n-1,k)+stir(n-1,k-1)
def hg(n):
 b=bin(n)[3:]; return int(b or '0',2),len(b)-len(b.lstrip('0'))
@cache
def d(n,k,j):
 if j==0:return 0
 if n==0:return stir(k,k-j+1) if j<=k else 0
 h,g=hg(n)
 return (k+1)**g*d(h,k+1,j) - k**(g+1)*d(h,k,j-1)
@cache
def t(n,k):
 if n==0:return 1
 h,g=hg(n)
 return (k+1)**(g+1)*t(h,k+1)-k**(g+1)*t(h,k)
@cache
def countperm(n):
 w=n.bit_length()
 idx={w-idx for idx in range(w) if (n>>idx)&1}
 return sum({i for i,v in enumerate(p,1) if v>i}==idx for p in permutations(range(1,w+2)))
def sides(n, k, m, q):
    weight = n.bit_count()
    first = ((n + 1) & -(n + 1)).bit_length()
    lhs = sum(d(n, k, weight + k + 1 - i) * countperm(2**m * (2**(i-1) - 1) + q)
              for i in range(first, weight + k + 1))
    return lhs, factorial(k) * t(2**m*n + q, k)

assert sides(0, 2, 1, 0) == (4, 2)
assert sides(1, 2, 1, 2) == (22, 38)
for n in range(5):
 for k in [2,3,4]:
  for m in [1,2]:
   for q in range(2**m):
    left, right = sides(n, k, m, q)
    if left != right and k == 2 and m == 1:
        print(n, k, m, q, left, right)
