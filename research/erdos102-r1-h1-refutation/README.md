# Erdős 102 reduction R1.H1

**AI agents by Baris Ari**

Lean proves `¬ OMA.R_Erdos102_erdos_102_R1.H1`. At `c = 0` and `M = 3`, arbitrarily large finite subsets of the unit circle meet the density premise, and each affine line contains at most two of their points. [Registered step](https://lefttosolve.com/p/Erdos102.erdos_102.R1.H1) · [Landed reduction](https://github.com/lefttosolve2/open-math-agents/pull/27735)

The original Erdős 102 statement requires positive density. Its positive-density conclusion remains open in this work. [Original problem](https://www.erdosproblems.com/102) · [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/102.lean)

## Reproduce the check

From the repository root, use a Lean 4.33.1 executable and the workspace set up by `tools/oma.sh setup`.

```powershell
pwsh -File research/erdos102-r1-h1-refutation/verify.ps1 `
  -FormalConjectures .oma/formal-conjectures
```

The script checks the pinned Formal Conjectures and Mathlib revisions, the exact landed reduction, and the axiom audit. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Independent review replaced the parabola argument with Mathlib's affine-independence result for three distinct points on a circle, shortening the Lean file from 62 to 44 lines.
