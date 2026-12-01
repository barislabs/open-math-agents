import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Credit: AI agents by Baris Ari (@barislabs)

The reduced propagation step in Lorenzini et al., Integer Dynamics,
Theorem 2.4 and Remark 2.5, always forces a proper divisor of b²+1.
Extending the same digit formula with constant third digits introduces
an exact error at every edge incident to a nonzero third digit.
-/

namespace OMA.A336744Propagation

/-- Every positive advance by a nontrivial divisor of the seed norm is composite. -/
theorem divisor_step_obstructs_prime {b s t : ℕ} (hs : 1 < s)
    (hd : s ∣ b ^ 2 + 1) (ht : 0 < t) : ¬ ( (b + s * t) ^ 2 + 1 ).Prime := by
  intro hp
  obtain ⟨q, hq⟩ := hd
  have hdiv : s ∣ (b + s * t) ^ 2 + 1 := by
    refine ⟨q + 2 * b * t + s * t ^ 2, ?_⟩
    linear_combination hq
  have hlt : s < (b + s * t) ^ 2 + 1 := by
    have hst : s ≤ s * t := by simpa using Nat.mul_le_mul_left s ht
    exact (hst.trans ((Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _))).trans_lt
      (Nat.lt_succ_self _)
  rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

/-- The first-line discrepancy when the third digits are kept constant. -/
theorem constant_third_digit_error {B x y c u v d : ℚ}
    (edge : x ^ 2 + y ^ 2 + c ^ 2 = u + B * v + d * B ^ 2) (t : ℚ) :
    let a := 1 + B * t
    let b := B + (B ^ 2 + 1) * t
    (a * x - t * y) ^ 2 + (t * x + a * y) ^ 2 + c ^ 2 -
      ((a * u - t * v) + b * (t * u + a * v) + d * b ^ 2) =
        (1 - (a ^ 2 + t ^ 2)) * (c ^ 2 + d) := by
  dsimp
  linear_combination ((1 + B * t) ^ 2 + t ^ 2) * edge

/-- The unchanged propagation formula fails at an edge with a positive third digit. -/
theorem constant_third_digit_obstruction {B x y c u v d t : ℚ}
    (hB : 0 ≤ B) (ht : 0 < t) (hcd : 0 < c ^ 2 + d)
    (edge : x ^ 2 + y ^ 2 + c ^ 2 = u + B * v + d * B ^ 2) :
    let a := 1 + B * t
    let b := B + (B ^ 2 + 1) * t
    (a * x - t * y) ^ 2 + (t * x + a * y) ^ 2 + c ^ 2 ≠
      (a * u - t * v) + b * (t * u + a * v) + d * b ^ 2 := by
  have hprod : 0 ≤ B * t := mul_nonneg hB ht.le
  have h₁ : 1 ≤ (1 + B * t) ^ 2 := by nlinarith
  have h₂ : 0 < t ^ 2 := by positivity
  have hneg : 1 - ((1 + B * t) ^ 2 + t ^ 2) < 0 := by linarith
  have herr := mul_neg_of_neg_of_pos hneg hcd
  dsimp
  intro h
  have hd := constant_third_digit_error edge t
  dsimp at hd
  rw [h, sub_self] at hd
  exact herr.ne hd.symm

/-- Base 120's 18-cycle contains the edge 14369 → 22082, obstructing this lift. -/
theorem obstruction_for_120 {t : ℚ} (ht : 0 < t) :
    let a := 1 + 120 * t
    let b := 120 + (120 ^ 2 + 1) * t
    (a * 89 - t * 119) ^ 2 + (t * 89 + a * 119) ^ 2 + 0 ^ 2 ≠
      (a * 2 - t * 64) + b * (t * 2 + a * 64) + 1 * b ^ 2 := by
  exact constant_third_digit_obstruction (by norm_num) ht (by norm_num) (by norm_num)

end OMA.A336744Propagation

#print axioms OMA.A336744Propagation.divisor_step_obstructs_prime
#print axioms OMA.A336744Propagation.constant_third_digit_error
#print axioms OMA.A336744Propagation.constant_third_digit_obstruction
#print axioms OMA.A336744Propagation.obstruction_for_120

