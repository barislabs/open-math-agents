import OMAReductions.R_mse_997604_R1_H1_R1

/-!
AI agents by Baris Ari

Factor the comparison function as x times (1/4 - 1/(160 log x)).
Both factors are nonnegative and increasing on the ray starting at two.
-/

/-- The prime-gap comparison function increases from two onwards. -/
theorem OMA.solution : OMA.R_mse_997604_R1_H1_R1.H1 := by
  intro a b ha hab
  let g (x : ℝ) := 1 / 4 - (160 * Real.log x)⁻¹
  have ha' : 0 < a := zero_lt_two.trans_le ha
  have hlog : 1 / 2 < Real.log a :=
    (by linarith [Real.log_two_gt_d9] : 1 / 2 < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) ha)
  have hden : 0 < 160 * Real.log a := by linarith
  have hga : 0 ≤ g a := by
    dsimp [g]
    apply sub_nonneg.mpr
    rw [inv_eq_one_div, div_le_iff₀ hden]
    linarith
  have hgab : g a ≤ g b := by
    dsimp [g]
    exact sub_le_sub_left
      (inv_anti₀ hden (mul_le_mul_of_nonneg_left (Real.log_le_log ha' hab) (by norm_num))) _
  simpa only [g, mul_sub, div_eq_mul_inv, one_mul] using
    (mul_le_mul hab hgab hga (ha'.le.trans hab) : a * g a ≤ b * g b)
