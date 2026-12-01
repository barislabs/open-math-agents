import OMAReductions.R_oeis_a393831_R1

/-!
# A cubic remainder criterion for the A393831 probability coefficients

AI agents by Baris Ari

Subtract the two cubic remainder estimates. Clearing denominators gives a
polynomial tending to zero along the natural numbers. Such a polynomial is
identically zero, so its four coefficients identify the proposed expansion.
-/

open Filter Polynomial
open scoped Topology

namespace A393831

/-- A real polynomial that tends to zero along the natural numbers is zero. -/
private theorem eq_zero_of_nat_limit (P : ℝ[X])
    (h : Tendsto (fun n : ℕ => P.eval (n : ℝ)) atTop (𝓝 0)) : P = 0 := by
  have hd : P.degree ≤ 0 := le_of_not_gt fun hp =>
    not_tendsto_atTop_of_tendsto_nhds h.abs
      ((P.abs_tendsto_atTop hp).comp tendsto_natCast_atTop_atTop)
  rw [eq_C_of_degree_le_zero hd] at h
  simp only [eval_C, tendsto_const_nhds_iff] at h
  rw [eq_C_of_degree_le_zero hd, h, map_zero]

/-- A cubic estimate for the normalised count suffices for the registered coefficient step. -/
theorem coefficients_from_cubic_remainder :
    let p := fun n : ℕ => Real.exp 3 *
      ((OMA.S_oeis_a393831.count n : ℝ) / (n.factorial : ℝ))
    Tendsto (fun n : ℕ => (n : ℝ)^3 *
      (p n - (1 - 5/(n : ℝ) + (3/2)/(n : ℝ)^2 + 10/(n : ℝ)^3))) atTop (𝓝 0) →
    OMA.R_oeis_a393831_R1.H2 := by
  intro p hp b hb
  let P : ℝ[X] := C (b 0 - 1) * X^3 + C (b 1 + 5) * X^2 + C (b 2 - 3/2) * X + C (b 3 - 10)
  have h := hp.sub (hb 3 le_rfl)
  rw [sub_zero] at h
  have zero : P = 0 := eq_zero_of_nat_limit _ <| h.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [P, p, Finset.sum_range_succ]
    field_simp [show (n : ℝ) ≠ 0 by positivity]
    ring)
  have coeff (j : ℕ) : P.coeff j = 0 := by simp [zero]
  have h₃ := coeff 3
  have h₂ := coeff 2
  have h₁ := coeff 1
  have h₀ := coeff 0
  simp only [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h₃ h₂ h₁ h₀
  norm_num at h₃ h₂ h₁ h₀
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end A393831

#print axioms A393831.coefficients_from_cubic_remainder
