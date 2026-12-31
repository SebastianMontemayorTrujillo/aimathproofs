# OEIS A110073 investigation

**The general conjecture is false.** [Left to Solve](https://lefttosolve.com/p/oeis-a110073) credits @julianibarz with a [Lean refutation](https://lefttosolve.com/r/26608#proofs/oeis-a110073.lean) on 7 December 2026. The term `n = 4 × 475859 × 1712150619380417 = 3258969126350983412812` is congruent to 12 modulo 80. It cannot be of the proposed form `80p + 10`. It lies outside the local theorem for `n = 10q` with prime `q > 5`.

The local search found no exception through $10^9$. There were 62,679 terms, with the last at 999,993,530. The only terms at or below 76 were 1, 2, 4, 10 and 76.

Farideh Firoozbakht's A110073 defines a term by $\sigma(n)=2n-\phi(\phi(n))$, with $\sigma$ the sum of positive divisors and $\phi$ Euler's totient. Charles R. Greathouse IV's b-file contains 10,000 rows and ends at 118,666,490. An independent prime sieve reproduced all its rows from the five small terms and the odd prime pairs $p,8p+1$. A158014 and A023228 tabulate the prime pairs in opposite coordinates. Their first pair is $p=2,\ 8p+1=17$, which gives $n=170$ and fails the A110073 equation. A110073's conjecture states necessity, and its sufficient condition uses odd $p$. A110074 is the linked variant with coefficient 3 on the iterated totient. [A110073](https://oeis.org/A110073) · [A110073 b-file](https://oeis.org/A110073/b110073.txt) · [A158014](https://oeis.org/A158014) · [A023228](https://oeis.org/A023228) · [A110074](https://oeis.org/A110074)

## Reduction for a prime factor

Write $n=bq$ where $q$ is prime and $q\nmid b$, and define

$$
S=\sigma(b),\quad C=\phi(b),\quad F=\phi(C),\quad D=2b-S,\quad E=2(S-b),\quad m=q-1.
$$

Multiplicativity gives the exact equation $\phi(Cm)=D m-E$. Let $R$ be the product of the distinct prime factors of $m$ that do not divide $C$, and set $t=m/R$. Euler's product formula gives $\phi(Cm)=Ft\phi(R)$, so

$$
t\bigl(D R-F\phi(R)\bigr)=E.
$$

Any solution with $b>1$ has $D,E>0$ and $t\mid E$. Every prime of $t$ outside $C$ must occur in $R$. For $b>2$ and odd $q$, $C$ and $t$ are both even.

Writing $R=R_0r$ with $r$ the largest prime of $R$ gives a single linear equation for $r$:

$$
\bigl(DR_0-F\phi(R_0)\bigr)r=E/t-F\phi(R_0).
$$

If $D>F$, then $m\le E/(D-F)$. If $D=F$, then $F\mid E$ and $R-\phi(R)=E/(Ft)$. When $R$ is composite, its smallest prime $s$ satisfies $R/s\le R-\phi(R)$, giving $R\le (E/(Ft))^2$.

For $m=dr$ with $r$ prime and $r\nmid Cd$, the same equation is $(Dd-\phi(Cd))r=E-\phi(Cd)$. Hence a family with a free $r$ requires $Dd=\phi(Cd)=E$. Since $d$ is even for a free odd $r$ with $dr+1$ prime, $D(d+2)=2b$ implies $D\mid b$ and $d=2(b/D-1)$. The qualifying cofactors lie in A271816, the deficient-perfect numbers studied by Tang and Feng. Checking every $b\le10^7$ and all 273 published rows of A271816 through 1,923,975,882,496 gave only $b=10,d=8$. [A271816](https://oeis.org/A271816) · [A271816 b-file](https://oeis.org/A271816/b271816.txt) · [Tang and Feng, On deficient-perfect numbers](https://doi.org/10.1017/S0004972714000082)

## Exact subclasses

- For $n=10q$, $q>5$ prime, the equation reduces to $m-2\phi(m)=8$. Writing $m=2^a u$ with $u$ odd and $a\ge1$ gives $2^a(u-\phi(u))=8$. The right side implies $u>1$, so $u-\phi(u)$ is odd. Hence $a=3$ and $\phi(u)=u-1$, which forces $u$ prime. The reverse implication follows by substitution. Lean verifies both directions.
- For $n=2pq$ with distinct odd primes $p<q$, $\phi(\phi(n))\le(p-1)(q-1)/2$, which gives $(p-5)(q-5)\le32$. The case $p=3$ is abundant. For $p\ge7$, the bound leaves $p=7$, $q=11,13,17,19$, giving $\sigma(n)+\phi(\phi(n))-2n=-4,-4,-12,-16$, respectively. For $p=5$ the $10q$ equivalence applies.
- For $n=2p^a$ with $p$ odd and $a\ge1$, the necessary equation is $3\sigma(p^a)+\phi(\phi(p^a))=4p^a$. For $p\ge7$ the left side divided by $p^a$ is below $3p/(p-1)+(p-1)/(2p)\le 7/2+3/7<4$. For $p=3$, $3\sigma(p^a)\ge4p^a$ and the iterated totient is positive. For $p=5,\ a\ge2$, the equation gives $7\cdot5^{a-2}=3$. The remaining solution is $n=10$.
- For odd prime powers $n=p^a>1$, $\sigma(n)/n<p/(p-1)\le3/2$ and $\phi(\phi(n))\le\phi(n)/2\le n/2$. For $n=2^a$, the equation requires $\phi(\phi(n))=1$, which gives exactly $n=1,2,4$.
- For odd $n=p^a q^b$ with distinct primes $p<q$ and positive exponents, put $x=(1-1/p)(1-1/q)$. Then $(\sigma(n)+\phi(\phi(n)))/n<1/x+x/2<2$ if $x\ge20/33$. Only the pairs $(3,5)$ and $(3,7)$ remain. For $(3,7)$, since $6\mid\phi(n)$, the iterated totient contributes at most $4/21$ to the ratio and $\sigma(n)/n<7/4$. For $(3,5)$ with either exponent 1, the sum is below $2n$ by the prime-power formulas. With both exponents at least 2, put $X=3^{a-2},Y=5^{b-2}$. The equation gives $(31X-125)(31Y-27)=3344$. For $Y=1$ it requires $X=31$. For $Y=5,25$, the second factors 128 and 748 do not divide 3344. For $Y\ge125$ the second factor exceeds 3344. This excludes the final odd two-prime case.

For repeated largest prime $q$, write $n=bq^a$ with $a\ge2$. Since $q\nmid\phi(b)$, the iterated totient is $\phi(C(q-1))(q-1)q^{a-2}$. Reduction modulo $q-1$ gives $q-1\mid(a+1)S-2b$. At $a=2$ this gives a finite divisor list for $q-1$. At $a\ge3$, reducing modulo $q^{a-2}$ gives $q^{a-2}\mid S$, which bounds both $q$ and $a$ from the factorization of $S$.

When $D=F$, the cofactor $b$ itself solves A110073. Among the known terms, $b=76$ cannot be extended by a coprime prime because $F=12$ fails to divide $E=128$. For $b=10Q>76$ from the known family, $F=2Q-18$ and $E=16Q+36$, so $F\mid E$ would force $2Q-18\mid180$. The only $Q<100$ in the family are 41 and 89, yielding 64 and 160, neither a divisor of 180. For $b=4$, the equation is $m-2\phi(m)=6$, which gives $m=2u$ with $u$ odd and $u-\phi(u)=3$. If the least prime divisor of composite $u$ is $s$, then $3\ge u/s\ge s\ge3$, giving $u=9$ and $n=76$. For $b=2$, writing $m=2^a u$ gives $2^{a-1}(2u-\phi(u))=2$, which forces $u=1,a=2$ and $n=10$.

## Reproduction and remaining cases

Run from the A110073 subdirectory. The direct sieve uses segmented factorization of $n$ and a byte table of least prime factors to evaluate the second totient. The smooth search builds factorizations from primes through 47 and prunes when $\sigma(n)/n\ge2$, since adding prime factors can only increase that ratio.

~~~sh
g++ -O3 -std=c++17 sieve.cpp -o /tmp/a110073-sieve
/tmp/a110073-sieve 1000000000
g++ -O3 -std=c++17 smooth.cpp -o /tmp/a110073-smooth
/tmp/a110073-smooth 1000000000000000000 47
g++ -O3 -std=c++17 cofactors.cpp -o /tmp/a110073-cofactors
/tmp/a110073-cofactors families 10000000
/tmp/a110073-cofactors 1000000 2 0
/tmp/a110073-cofactors 500000 20000 2
/tmp/a110073-cofactors 150000 1000 3
/tmp/a110073-cofactors 100000 1000 4
/tmp/a110073-cofactors 50000 251 5
curl -fsSL https://oeis.org/A110073/b110073.txt -o /tmp/a110073-b110073.txt
curl -fsSL https://oeis.org/A271816/b271816.txt -o /tmp/a110073-b271816.txt
python3 check_bfiles.py /tmp/a110073-b110073.txt /tmp/a110073-b271816.txt
~~~

The smooth run visited 28,824,611 deficient integers through $10^{18}$. Its matches were exactly 1, 2, 4, 10, 76 and 410. The repeated-largest-prime run checked 484,402 candidates for all $2\le b\le10^6$ and found no exceptions.

In a cofactor run with arguments $B,P,K>0$, $b\le B$, the largest prime factor $q$ occurs once, $q<2^{64}$, and $R$ has at most $K$ prime factors. All its prime factors except the largest are at most $P$. In command order the four runs took 5,789,809, 1,611,284, 22,255,422 and 17,775,984 recursion visits, all with zero exceptions. The exact $b=10$ theorem covers that cofactor.

The search limits above describe the coverage of the local programs. For larger cofactors and additional prime supports of $q-1$, the same reduction gives $D R-F\phi(R)=E/t$. When $D<F$, the upper bound $\phi(C(q-1))\le F(q-1)$ gives no upper bound on $q$. For $b>10^6$, the local programs only cover repeated largest primes within the direct and smooth search bounds.

## Lean verification

The file formalizes the prime-cofactor identity, the free-prime sufficient condition and the exact $n=10q$ equivalence using mathlib's divisor sum and totient. Run from the repository root with the pinned toolchain and mathlib.

~~~sh
lake env lean -j 1 --error=warning oeis/A110073.lean
~~~

The command completed with exit status 0. The three exported theorems depend on propext, Classical.choice and Quot.sound only. Their axiom reports are in [lean.log](lean.log).
