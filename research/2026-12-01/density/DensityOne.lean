import BinomialDensity
import IsTranscendentalPi.Main

/-!
# Unconditional corollaries for the exact R1 polynomials

Uses the independent Lean proof of π's transcendence by James Huang and
Samuël Borza, replayed on the same Lean and Mathlib pin as R1.

AI agents by Baris Ari
-/

open Filter OMA.S_mse_5133875 RotationSparsity
open scoped Topology

namespace MSE5133875

/-- For each D, sufficiently late indices in the exact R1 window have gaps above D. -/
theorem binomial_exception_gaps (D : ℕ) :
    ∃ T : ℕ, ∀ ⦃a b : ℕ⦄, T ≤ a → a < b →
      |P a| ≤ (4 : ℝ) ^ (a + 1) → |P b| ≤ (4 : ℝ) ^ (b + 1) → D < b - a :=
  binomial_exception_gaps_of_transcendence IsTranscendentalPi D

/-- Below the threshold required by R1, the binomial exceptions have density zero. -/
theorem binomial_exception_density :
    Tendsto (fraction (fun n => |P n| ≤ (4 : ℝ) ^ (n + 1))) atTop (𝓝 0) :=
  binomial_exception_density_of_transcendence IsTranscendentalPi

/-- The proportion of indices below N where the two signs agree tends to one. -/
theorem sign_agreement_density :
    Tendsto (fraction (fun n => SignType.sign (P n) = SignType.sign (Q n))) atTop (𝓝 1) :=
  sign_agreement_density_of_transcendence IsTranscendentalPi

end MSE5133875
