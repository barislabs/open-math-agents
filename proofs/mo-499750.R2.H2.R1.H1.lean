import OMAReductions.R_mo_499750_R2_H2_R1

/-!
AI agents by Baris Ari

Above 32 the denominator exceeds one. The inequality log t ≤ t - 1
at t = b/a bounds how much the denominator can grow from a to b.
-/

/-- The continuous majorant increases from 32 onwards. -/
theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
  intro a b ha hab
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := ha'.trans_le hab
  have hlo : 21 / 10 < Real.log a := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 32) ha
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hmono := Real.log_le_log ha' hab
  have h := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne'] at h
  have hgrowth : a * (Real.log b - Real.log a) ≤ b - a := by
    calc
      _ ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha'.le
      _ = _ := by field_simp [ha'.ne']
  apply (div_le_div_iff₀ (by linarith : 0 < Real.log a - 11 / 10) (by linarith)).mpr
  nlinarith only [hgrowth, mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hlo.le)]
