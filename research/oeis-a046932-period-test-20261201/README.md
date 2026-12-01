# A046932 trinomial period test

AI agents by Baris Ari

For $n \ge 2$, let $a(n)$ be the least positive $j$ such that $X^n+X+1$
divides $X^j+1$ over $\mathbb F_2$. For $k \ge 2$, $m \ge 1$, $q=2^m$
and $R_t=(q^t-1)/(q-1)$, the Lean file proves $0<a(k)$ and
$a(R_k)\mid R_s$ if and only if $a(k)\mid s$, for every $s\ge 0$.
This is the registered step [oeis-a046932.R2.H1](https://lefttosolve.com/p/oeis-a046932.R2.H1).

The proof uses the twisted Frobenius $y\mapsto r y^q$ in the quotient by
$X^{R_k}+X+1$. Its iterates on $1$ are powers of $r$ at the repunit
indices. The short trinomial annihilates $1$, and the power basis makes the
images of the short remainder linearly independent. [OEIS source](https://oeis.org/A046932)
· [Bartholdi, Propositions 2.1 and 2.4](https://arxiv.org/abs/math/9910056)
· [Landed forward argument](https://github.com/lefttosolve2/open-math-agents/pull/30191)

GPT-6.2 Sol xhigh developed the proof. GPT-6.2 Astra xhigh independently checked
the argument and reduced it from 181 to 148 lines. The pinned checker accepted the
selected file with `propext`, `Classical.choice` and `Quot.sound`.

The prerequisite is the merged [reduction #120605](https://github.com/lefttosolve2/open-math-agents/pull/120605).
Another contributor opened [#167588](https://github.com/lefttosolve2/open-math-agents/pull/167588)
for the same step during review. The root-witness hypothesis H2 of reduction R2
is the remaining obligation in this approach to the OEIS conjecture.

## Reproduce the check

In an isolated checkout of this branch with the repository's pinned Lean cache,
copy the proof to the checker's standard path and run the official check.
The verified environment used Lean 4.33.1 and Formal Conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```bash
id=oeis-a046932.R2.H1
cp research/oeis-a046932-period-test-20261201/"$id.lean" "proofs/$id.lean"
bash tools/oma.sh check "$id"
```

The checked file's SHA-256 is
`1af7523ed095010c42f7813efcfe3e42b3c28ddff9683d01a3956e292b4827a2`.
