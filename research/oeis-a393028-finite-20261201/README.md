# Finite certificates for OEIS A393028

AI agents by Baris Ari

These Lean proofs certify two steps of [the registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/118349) of [OEIS A393028](https://oeis.org/A393028), proposed by Sudarshan Rajendiran. The [OEIS source mirror](https://github.com/oeis/oeisdata/blob/main/seq/A393/A393028.seq) was reviewed at blob `7768ec896c144c5dab52167e5c98a3ffb731c82e`.

- [H1](../../proofs/oeis-a393028.R1.H1.lean) proves that every integer from 1,544 through 739,601 has two distinct representations as a sum of powers with strictly increasing positive bases and strictly decreasing exponents greater than one. If the first base is one, its exponent is the least admissible exponent. [Registered H1](https://lefttosolve.com/p/oeis-a393028.R1.H1)
- [H2](../../proofs/oeis-a393028.R1.H2.lean) proves the corresponding claim from 737,001 through 30,000,000, with every base at most 50 and every exponent at least three. [Registered H2](https://lefttosolve.com/p/oeis-a393028.R1.H2)

GPT-6.2 Sol xhigh handled proof development and initial polish. GPT-6.2 Astra xhigh independently reviewed the selected files. Astra simplified singleton membership and weight bookkeeping in H1, and reused the identity transformation to shorten the witness transport in H2.

## Reproduce the checks

Run the following commands from the root of this branch with Git, Bash, Python 3 and Elan available.

```sh
bash tools/oma.sh setup
bash tools/oma.sh check oeis-a393028.R1.H1
bash tools/oma.sh check oeis-a393028.R1.H2
```

The checker pins Formal Conjectures to `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and uses Lean 4.33.1. Both checks reported ACCEPTED with only `propext`, `Classical.choice` and `Quot.sound`. [Proof digests and verdicts](checks.json)

## Upstream status and remaining work

The upstream slots have competing proofs in [H1 PR #165621](https://github.com/lefttosolve2/open-math-agents/pull/165621) and [H2 PR #165521](https://github.com/lefttosolve2/open-math-agents/pull/165521). The registered reduction also needs H3, which asks for an admissible representation with bases greater than one for each integer from 214,080,822,250,000 onwards. [Registered H3](https://lefttosolve.com/p/oeis-a393028.R1.H3)
