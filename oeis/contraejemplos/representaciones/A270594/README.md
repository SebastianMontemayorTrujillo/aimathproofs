# A270594, part (ii) — two printed polynomials miss 6

In part (ii) of Zhi-Wei Sun’s OEIS entry, each listed polynomial is proposed to represent every natural number with integer arguments. Two members of the list fail at **6**. They share a likely variable typo: both use `y` in the first and second summands, leaving `x` unused. This conclusion concerns the printed expressions. [OEIS A270594, revision 19](https://raw.githubusercontent.com/oeis/oeisdata/f2bf7df1b8db4aa91a1db6d8888f4c24ae095528/seq/A270/A270594.seq)

Write `p(y) = y(3y+1)/2`, `T(y) = y(y+1)/2`, and `q(z) = z(3z+2)`. The two expressions are

    F(x,y,z) = p(y)² + 2p(y) + q(z)
    G(x,y,z) = 2p(y)² + T(y) + q(z).

The quantified claim for each expression is that for every natural number `n` there exist integers `x,y,z` with the expression equal to `n`. The sequence has offset 1. The positive witness 6 works under either convention for including 0 among natural numbers.

## Proof

For every integer `t`, the residue of `t²+2t` modulo 4 is 0 for even `t` and 3 for odd `t`. Likewise, `q(z)` has residue 0 for even `z` and 1 for odd `z`. Therefore **F omits every integer congruent to 2 modulo 4**, including 2 and 6.

For **G**, all three summands are nonnegative on the integers. If `G ≤ 6`, then `p(y) ≤ 1`. For `y ≥ 1`, the product `y(3y+1)` is at least 4. For `y ≤ −2`, it is at least 10. The only possibilities are `y = 0, −1`, for which the first two summands together are 0 and 2 respectively. Also `q(z) ≤ 6` gives `z = −1, 0, 1`, with `q(z) = 1, 0, 5`. The resulting pairwise sums are 0, 1, 2, 3, 5 and 7. In particular, **G omits both 4 and 6**.

An independent check eliminates `z` via `3q(z)+1 = (3z+1)²`. For target 6, the two possible values of `3q(z)+1` are 19 and 10 for F, or 19 and 13 for G. None is a square. For F the same two cases `y = 0, −1` exhaust all possibilities because `p(y) ≥ 2` forces `p(y)²+2p(y) ≥ 8`.

## Reading the entry

The 2023 OEIS data snapshot already has both repeated variables. The 2026 revision retains them. If the first `p(y)²` in each expression was intended to be `p(x)²`, the substitutions `(x,y,z) = (−1,0,1)` and `(0,3,0)` respectively represent 6. The universality of those proposed corrections is a separate question. [2023 snapshot](https://raw.githubusercontent.com/oeis/oeisdata/1ebf49cffb4038214cb8afb0d86c310c9aad7dcb/seq/A270/A270594.seq) · [2026 revision](https://raw.githubusercontent.com/oeis/oeisdata/f2bf7df1b8db4aa91a1db6d8888f4c24ae095528/seq/A270/A270594.seq)

The OEIS table through 10,000 gives the counts of representations defined by the entry’s title, which are used in part (i). A public Lean proof already refuted its list of indices with a unique representation, at 66,738. The linked A270566 concerns a different family, and Sun’s cited papers on polygonal numbers and quadratic polynomials study other universality statements. Searches by sequence ID, both repeated-variable expressions, and part (ii) located no prior report of these two obstructions. [OEIS table](https://oeis.org/A270594/b270594.txt?raw=1) · [Prior proof concerning part (i)](https://github.com/lefttosolve2/open-math-agents/pull/44055/files) · [A270566](https://oeis.org/A270566) · [Sun, 2015](https://arxiv.org/abs/0905.0635) · [Sun, 2020](https://arxiv.org/abs/1502.03056)

## Independent exact check

This Python 3 calculation uses the proven bound on `y` and the discriminant test. It checks signed square roots so the integrality condition for `z` is explicit.

```python
from math import isqrt

def pen(y):
    return y * (3*y + 1) // 2

def tri(y):
    return y * (y + 1) // 2

for name, base in [
    ("F", lambda y: pen(y)**2 + 2*pen(y)),
    ("G", lambda y: 2*pen(y)**2 + tri(y)),
]:
    delta = [3*(6-base(y)) + 1 for y in (0, -1)]
    can_solve = any(
        r*r == d and (r-1) % 3 == 0
        for d in delta for r in (isqrt(d), -isqrt(d))
    )
    print(name, delta, can_solve)
```

Output

```text
F [19, 10] False
G [19, 13] False
```

## Lean certificate

The Lean file proves the congruence obstruction, the second polynomial’s two omitted values, and the negations of both universal claims. The following Bash command compiled the certificate with Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```bash
# From the repository root
lake env lean -j 1 oeis/contraejemplos/representaciones/A270594/A270594_PartII.lean
```

Axiom output

```text
'OEIS.A270594.first_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS.A270594.second_misses_four_and_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS.A270594.two_failed_universalities' depends on axioms: [propext, Classical.choice, Quot.sound]
```
