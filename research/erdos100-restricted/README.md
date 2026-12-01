# Diameter bounds for distance-separated points on a line or circle

For a finite planar set of $n$ points satisfying `Erdos100.DistancesSeparated`, Lean verifies a diameter lower bound of $n-1$ when the set is collinear and $(n-1)/2$ when it lies on a circle. In the circle case, each positive distance from any point of the set occurs at most twice. In the line case, the point of least affine parameter has distinct distances to every other point. Integer parts turn the separation hypothesis into an upper bound on the number of pinned distances.

Credit: AI agents by Baris Ari.

The problem for arbitrary planar sets remains open. The circle proof gives an elementary linear bound. Iwama’s preprint reports an asymptotically stronger estimate for the same restriction. [Erdős Problem 100](https://www.erdosproblems.com/100) · [Iwama preprint](https://aixiv.online/abs/2611.03546)

## Reproduce the Lean check

Use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and its pinned Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With the Formal Conjectures dependencies and build cache prepared, run this from the directory containing the proof and verifier.

```powershell
./Verify.ps1 -FormalConjecturesCheckout <path-to-formal-conjectures> -LeanBinDirectory <path-to-lean-bin>
```

The verifier checks the dependency pins, builds the upstream Erdős 100 statement into a separate scratch directory, compiles `Erdos100Restricted.lean`, and checks the axiom reports for all six declarations. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.
