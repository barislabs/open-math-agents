import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
The principal square-root iteration in A351509 converges geometrically to one at each
point of the closed unit disk other than one. The first error is strictly below one.
This gives an invariant error disk and a positive lower bound on the square root’s real part.

Source: Paul D. Hanna, OEIS A351509, https://oeis.org/A351509
Reduction: https://github.com/lefttosolve2/open-math-agents/pull/120469
Credit: AI agents by Baris Ari. The global trapping argument is due to minimumnz.
-/

namespace A351509GlobalTrap

open Complex Filter
open scoped Topology

/-- The rescaled principal square-root recurrence from the registered step. -/
noncomputable def q (t : ℂ) : ℕ → ℂ :=
  Nat.rec 0 (fun _ v => (1 + t * (v - 1)) ^ ((1 : ℂ) / 2))

/-- The error relative to the fixed point one. -/
private noncomputable def e (t : ℂ) (n : ℕ) : ℂ := 1 - q t n

/-- The recurrence in terms of the error from one. -/
private theorem q_succ (t : ℂ) (n : ℕ) :
    q t (n + 1) = (1 - t * e t n) ^ ((1 : ℂ) / 2) := by
  rw [e, ← neg_sub (q t n) 1, mul_neg, sub_neg_eq_add]
  rfl

/-- Taking norms in the difference of squares propagates the error exactly. -/
private theorem norm_step (t : ℂ) (n : ℕ) :
    ‖e t (n + 1)‖ * ‖1 + q t (n + 1)‖ = ‖t‖ * ‖e t n‖ := by
  change ‖1 - q t (n + 1)‖ * _ = _
  rw [← norm_mul, ← norm_mul, mul_comm (1 - _) (1 + _), ← sq_sub_sq, one_pow, q_succ,
    ← cpow_mul_nat]
  norm_num

/-- Every noncritical unit-disk parameter puts the first iterate strictly inside the trap. -/
private theorem first_error_lt_one {t : ℂ} (ht : ‖t‖ ≤ 1) (hne : t ≠ 1) :
    ‖e t 1‖ < 1 := by
  have he : e t 0 = 1 := by simp [e, q]
  have hq : 0 < (q t 1).re := by
    rw [q_succ t 0, he, mul_one, one_div, cpow_inv_two_re, Real.sqrt_pos]
    exact div_pos (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
      (sub_nonneg.mpr ((re_le_norm t).trans ht))) (by norm_num)
  apply lt_of_mul_lt_mul_right _ (norm_nonneg (1 + q t 1))
  rw [one_mul, norm_step t 0, he, norm_one, mul_one]
  exact ht.trans_lt ((lt_add_of_pos_right _ hq).trans_le (re_le_norm (1 + q t 1)))

/-- Common parameter and first-error bounds give a common geometric estimate. -/
theorem geometric_error_of_bounds {t : ℂ} {m d : ℝ} (ht : ‖t‖ ≤ m)
    (hfirst : ‖1 - q t 1‖ ≤ d) (hm : m ≤ 1 + Real.sqrt (1 - m * d)) (n : ℕ) :
    ‖1 - q t (n + 1)‖ ≤ d * (m / (1 + Real.sqrt (1 - m * d))) ^ n := by
  let r := m / (1 + Real.sqrt (1 - m * d))
  have hm₀ : 0 ≤ m := (norm_nonneg t).trans ht
  have hd₀ : 0 ≤ d := (norm_nonneg _).trans hfirst
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by positivity)).mpr hm
  have step (n : ℕ) (hn : ‖e t n‖ ≤ d) : ‖e t (n + 1)‖ ≤ ‖e t n‖ * r := by
    have hprod : (t * e t n).re ≤ m * d := (re_le_norm _).trans
      (by rw [norm_mul]; gcongr)
    have hqr : Real.sqrt (1 - m * d) ≤ (q t (n + 1)).re := by
      rw [q_succ, one_div, cpow_inv_two_re]
      apply Real.sqrt_le_sqrt
      have h := re_le_norm (1 - t * e t n)
      simp only [sub_re, one_re] at h ⊢
      linarith
    have hden := (add_le_add_right hqr 1).trans (re_le_norm (1 + q t (n + 1)))
    dsimp [r]
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm _ m]
    calc _ ≤ ‖e t (n + 1)‖ * ‖1 + q t (n + 1)‖ := by gcongr
         _ = ‖t‖ * ‖e t n‖ := norm_step t n
         _ ≤ _ := by gcongr
  change ‖e t (n + 1)‖ ≤ d * r ^ n
  induction n with
  | zero => simpa [e] using hfirst
  | succ n ih =>
    have hn := ih.trans (mul_le_of_le_one_right hd₀ (pow_le_one₀ hr₀ hr₁))
    rw [pow_succ, ← mul_assoc]
    exact (step (n + 1) hn).trans (mul_le_mul_of_nonneg_right ih hr₀)

/-- Each noncritical point of the closed unit disk lies in a strict geometric trap. -/
theorem geometric_error {t : ℂ} (ht : ‖t‖ ≤ 1) (hne : t ≠ 1) :
    let d := ‖1 - q t 1‖
    d < 1 ∧ ∀ n : ℕ, ‖1 - q t (n + 1)‖ ≤ d * ((1 + Real.sqrt (1 - d))⁻¹) ^ n := by
  refine ⟨first_error_lt_one ht hne, fun n => ?_⟩
  simpa only [one_mul, one_div] using
    geometric_error_of_bounds ht le_rfl (le_add_of_nonneg_right (Real.sqrt_nonneg _)) n

/-- The unnormalised iterates converge to one throughout the noncritical closed unit disk. -/
theorem tends_to_one {t : ℂ} (ht : ‖t‖ ≤ 1) (hne : t ≠ 1) :
    Tendsto (q t) atTop (𝓝 1) := by
  obtain ⟨hd, hbound⟩ := geometric_error ht hne
  let d := ‖1 - q t 1‖
  let r := (1 + Real.sqrt (1 - d))⁻¹
  have hr : r < 1 :=
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (Real.sqrt_pos.2 (sub_pos.2 hd)))
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [r]; positivity) hr).const_mul d
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_sub_rev _ (1 : ℂ)]
  exact squeeze_zero (fun _ => norm_nonneg _) hbound (by simpa only [mul_zero] using hl)

#print axioms geometric_error_of_bounds
#print axioms geometric_error
#print axioms tends_to_one

end A351509GlobalTrap
