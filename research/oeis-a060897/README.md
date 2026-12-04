# Walks in two opposite quadrants of the square lattice

Let `A` count walks from the origin that stay in the union of the closed first and third quadrants, `B` count walks in the closed first quadrant, and `R` count returns to the origin within the first quadrant. The generating functions are graded by the number of cardinal steps. The proof establishes `(2 − R)(A − 1) = 2(B − 1)`, equivalent to Andrew Howroyd’s formula from 5 January 2023. David W. Wilson supplied the original sequence. [A060897](https://oeis.org/A060897), [A005566](https://oeis.org/A005566), [A005568](https://oeis.org/A005568)

A nonempty walk that stays in its initial quadrant contributes one of the two reflected copies of `B − 1`. A mixed walk has a unique first switch between quadrants. Its prefix ends at the origin and can be reflected into the first quadrant. The first step of its nonempty suffix determines which quadrant the prefix occupied. This bijection gives `A − 1 = 2(B − 1) + (R − 1)(A − 1)` by counting pairs of step lists with their lengths adding to the original length.

The upstream statement is in PR #194375. The dependent proof in this branch uses exactly that reviewed statement. Left to Solve requires the statement to merge before the proof can be filed upstream. [Statement PR](https://github.com/lefttosolve2/open-math-agents/pull/194375)

## Reproduce the proof check

Run the following from the root of this branch in Bash, with Git, GitHub CLI, and `lake` available.

```bash
tools/oma.sh setup
tools/oma.sh check oeis-a060897
```

The check used Lean `v4.33.1`, formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The kernel accepted `OMA.solution` with only `propext`, `Classical.choice`, and `Quot.sound`. [Checker verdict](verdict.json)

The reviewed statement has Git blob `1c3c67b794e291081065bd961f767f1fa64d05ba`. The selected proof has SHA-256 `c5e4e60751a4630e0c52266c8cc252c46ac4abb2202d3e7628500392720159cb`.

Formalisation and proof by AI agents by Baris Ari. GPT-6.2 Sol developed the proof. A separate GPT-6.2 Astra review checked the source interpretation, shortened the proof and selected the checked version.
