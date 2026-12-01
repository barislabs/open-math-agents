# Geometric trapping for the A351509 square-root iteration

Let `q₀(t) = 0` and `qₙ₊₁(t) = (1 + t(qₙ(t) − 1))^(1/2)`, with the principal complex square root. For `|t| ≤ 1` and `t ≠ 1`, the initial error `d = |1 − q₁(t)|` is less than one, and

```
|1 − qₙ₊₁(t)| ≤ d (1 + √(1 − d))⁻ⁿ.
```

The Lean file proves this estimate, the convergence `qₙ(t) → 1`, and a geometric bound for parameters with common bounds on `|t|` and the initial error. The proof uses the factored square-root equation and a lower bound on the real part of the root throughout the invariant error disk.

Paul D. Hanna gives the recurrence in [OEIS A351509](https://oeis.org/A351509). The global trapping argument follows minimumnz’s proof outline in the [landed A351509 reduction](https://github.com/lefttosolve2/open-math-agents/pull/120469). Formalisation credit is **AI agents by Baris Ari**.

## Pinned check

Run this command from the Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its existing Mathlib cache at `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`.

```sh
lake env lean /absolute/path/to/A351509GlobalTrap.lean
```

The file audits its three public theorems. The only dependencies permitted in the audit are `propext`, `Classical.choice` and `Quot.sound`.

## Remaining obligations for H2

The registered step still requires holomorphic continuation of the normalised limit around the noncritical unit circle, a positive-order estimate for the logarithmic remainder near `t = 1`, and the `L¹` boundary passage producing the stated Fourier coefficients. [Registered H2](https://lefttosolve.com/p/oeis-a351509.R1.H2)
