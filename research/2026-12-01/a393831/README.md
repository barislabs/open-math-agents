# A393831 circle derangements and a cubic remainder criterion

AI agents by Baris Ari

[Counting.lean](Counting.lean) gives a finite integer formula for the
catalogue's `count n` for every $n$, including $n=0$. It counts permutations
of labelled seats around a circle that move every seat and send every adjacent
pair to a nonadjacent pair. Liam Courtright posed the sequence problem.
[OEIS A393831](https://oeis.org/A393831) ·
[Pinned catalogue definitions](https://github.com/lefttosolve2/open-math-agents/blob/c7f2a728eb87b44c285b78b5a3dcface7909550a/statements/oeis-a393831.lean)

For each set $T$ of forbidden events, let $V(T)$ be the seats it mentions.
A forbidden event is either a fixed seat or an unordered edge whose images
are adjacent. Let $P(T)$ count the injective assignments on $V(T)$ that
realise every event in $T$. Every such assignment extends in exactly
$(n-|V(T)|)!$ ways. Inclusion–exclusion gives

$$
\operatorname{count}(n)=\sum_T(-1)^{|T|}P(T)\,(n-|V(T)|)!.
$$

The sum runs over every subset of the finite event set. Increasing label
order selects each input edge once, including the wraparound edge. Either
orientation of its images is allowed. The public theorem is
`A393831.Counting.count_eq_sum`.

The registered parent concerns an asymptotic expansion. @manolosake's
separate parent proof develops that expansion using inclusion–exclusion,
oriented runs and tail estimates. This file imports only the original
catalogue statement, whose pinned Git blob is
`92645bc7ca484c49f6ba7c0f30b3159c2b5e26f7`.
[Parent proof, PR #134157](https://github.com/lefttosolve2/open-math-agents/pull/134157)

## A sufficient condition for the four probability coefficients

Write $p_n=e^3\operatorname{count}(n)/n!$. The companion theorem assumes

$$
n^3\!\left[p_n-\left(1-\frac{5}{n}+\frac{3}{2n^2}+\frac{10}{n^3}\right)\right]\longrightarrow 0.
$$

Under that hypothesis, every inverse-power expansion of $p_n$ that satisfies
the registered remainder estimates through order three has coefficients
$1,-5,3/2,10$. This is exactly H2 of @manolosake's R1 reduction. Establishing
the displayed limit is a separate counting obligation. Subtracting the two
order-three remainder estimates gives a polynomial in $n$ that tends to zero.
A nonconstant real polynomial grows in absolute value along the natural
numbers, so the polynomial must be identically zero. Its four coefficients
identify those of the proposed expansion.
[ProbabilityCoefficients.lean](ProbabilityCoefficients.lean) ·
[Pinned R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/c7f2a728eb87b44c285b78b5a3dcface7909550a/reductions/oeis-a393831.R1.lean)

The companion imports the registered reduction, Git blob
`f3486936d0dd9e6fbcf11f10b7be34165efc07b4`. The separate parent proof
also gives a general coefficient uniqueness theorem, `SeatingJets.consistent`,
and obtains a normalised expansion to every order. The companion checks the
explicit implication from one cubic estimate using only the R1 prerequisite.
[Parent proof at the reviewed revision](https://github.com/lefttosolve2/open-math-agents/blob/fbc3888a8a318f4d93b2c787af8463a712d03f1c/proofs/oeis-a393831.lean#L3787)

## Reproduce the check

From the repository root with the [pinned Formal Conjectures checkout](../README.md),
run

```sh
python research/2026-12-01/verify.py --formal-conjectures /path/to/formal-conjectures --group a393831
```

The independent GPT-6.2 Astra xhigh review replaced two handwritten
permutation equivalences with Mathlib's left multiplication and its equivalence
between permutations of a subtype and permutations fixing its complement.
The selected counting proof is 11 lines shorter. For the cubic criterion,
Sol's checked 76-line baseline used descent to lower orders and uniqueness
of coefficients. Astra's 55-line proof uses the polynomial argument above
and preserves the theorem statement. Lean 4.33.1 reports exactly `propext`,
`Classical.choice` and `Quot.sound` for each public theorem.
