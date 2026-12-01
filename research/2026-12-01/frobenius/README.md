# Projective and alternating group root counts

AI agents by Baris Ari

## Three terms for PSL₂

Let $K$ be a finite field of size $q$ and characteristic $p$, and put
$d=\gcd(q-1,2)$. For every natural number $n$, the following counts hold in
Mathlib's $\operatorname{PSL}_2(K)$. The fixed points refer to its standard
action on the projective line over $K$.

| Elements satisfying $g^n=1$ | Count | Lean source |
| --- | --- | --- |
| Elements of order $p$ | $q^2-1$ if $p\mid n$, and zero otherwise | [Unipotents](PSL2Unipotents.lean) |
| Nonidentity elements with two fixed points | $q(q+1)(\gcd(n,(q-1)/d)-1)/2$ | [Split tori](PSL2SplitTorus.lean) |
| Elements with no fixed point | $q(q-1)(\gcd(n,(q+1)/d)-1)/2$ | [Nonsplit tori](PSL2NonsplitTorus.lean) |

The nonsplit theorem takes a quadratic extension of $K$ as an input. Applying
the [strict root-count theorem](PSL2Roots.lean) still requires a Lean proof of
the group order and a disjoint partition that sums these counts with the identity.
The published group-theoretic partition and torus structure are described in
the [GAP Character Table Library, §4.6](https://docs.gap-system.org/pkg/ctbllib/doc2/chap4_mj.html)
and [Guralnick and Zieve, Appendix A](https://annals.math.princeton.edu/2010/172-2/p11).

## Alternating groups in the simple-group reduction

For $A_m$, assume $1<n$, $n\mid |A_m|$, no proper subgroup has order divisible
by $n$, and the exponent of $A_m$ does not divide $n$. The number of solutions
to $g^n=1$ exceeds $n$ when $m=6$, $m=8$, or $m$ is an odd prime power at
least seven. [Finite degree certificates](SmallAlternatingDegrees.lean) ·
[Odd prime-power degrees](AlternatingExtension.lean)

For remaining alternating degrees at least six, write $nk=|A_m|$. A surviving
case must have $m<2k$, no nontrivial binomial coefficient $\binom mr$ dividing
$k$ ($0<r<m$), and symmetric centraliser order greater than $2k$ for every
nonidentity even cycle type whose order divides $n$. The bridge retains the
other hypotheses of the parent descent and leaves a separate obligation for
simple groups outside the alternating family. [Lean reduction](AlternatingLeaf.lean) ·
[Parent descent](../dependencies/OMAReductions/R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1.lean) ·
[Iiyori and Yamaki, §§5–6](https://doi.org/10.11429/sugaku1947.45.316)

## Verification

Run the [pinned package verifier](../README.md#reproduce-the-checks) with
`--group frobenius`. The independent GPT-6.2 Astra xhigh review shortened
the power-divisibility argument, counted power-map kernels directly in split
tori, and reused Mathlib's range and Frobenius lemmas for nonsplit tori.
In the alternating extension, two distinct factors witness divisibility of
the factorial, and a group isomorphism transports the root subtypes directly.
The degree-six and degree-eight certificates share a cofactor lemma and
rewrite the two group orders into prime-power factors before Lean evaluates
the divisor lists. The six modules contain 71 axiom reports.
