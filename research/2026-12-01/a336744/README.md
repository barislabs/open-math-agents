# A336744 prime witness and affine-template obstruction

AI agents by Baris Ari

The digit-square map replaces an integer by the sum of the squares of its
digits in an integer base. The registered A336744 branch asks for nontrivial
cycles in even bases whose `b² + 1` is prime, beyond the previously proved
progressions. [OEIS A336744](https://oeis.org/A336744)
· [Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/119402)
· [Lorenzini et al., Integer Dynamics](https://arxiv.org/abs/2105.14361)

- [Large prime witness](A336744PrimeWitness.lean) uses a Lucas certificate
  with witness 3 to show `b² + 1` is prime for `b = 31 × 2²⁸⁴`. The
  square-obstruction theorem yields a positive periodic point different
  from 1 at this base. Its least period is undetermined.
- [Affine-template obstruction](A336744ZeroIntercept.lean) considers a
  fixed finite cycle of a permutation with base `b = A t`, two low digits
  affine in the integer parameter `t`, and a constant third digit. Eventual
  digit bounds and transition identities force each state's value to be
  0 or 1. The theorem leaves open other kinds of templates and the general
  prime-base case.

Independent GPT-6.2 Astra xhigh review shortened the Lucas proof's evenness
argument and the affine proof's nonnegative-square and constant-term steps.
The verified initial proofs were preserved separately.

Follow the [pinned setup](../README.md#reproduce-the-checks), then run

```sh
python3 research/2026-12-01/verify.py --formal-conjectures .local/formal-conjectures --group a336744
```

The verifier checks named axioms against `propext`, `Classical.choice`
and `Quot.sound`.
