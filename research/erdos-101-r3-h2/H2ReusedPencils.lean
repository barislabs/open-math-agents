import Mathlib

/-! Projective coordinates and slope transport between two rays through a
middle dot of an H2 record. -/

namespace H2ReusedPencils

/-- Sending the pivot to infinity takes the two rays to horizontal lines.
Collinearity on the crossing line is expressed in the new chart. -/
theorem cross_chart_identity {xa xb xc xd ya yb yc yd : ℝ}
    (ha : xa ≠ xc) (hb : xb ≠ xc) (hd : xd ≠ xc)
    (hline : (xb - xa) * (yd - ya) = (xd - xa) * (yb - ya)) :
    (1 / (xa - xc) - 1 / (xb - xc)) *
        ((yd - yc) / (xd - xc) - (yb - yc) / (xb - xc)) =
      (1 / (xd - xc) - 1 / (xb - xc)) *
        ((ya - yc) / (xa - xc) - (yb - yc) / (xb - xc)) := by
  field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr hb, sub_ne_zero.mpr hd]
  linear_combination (xb - xc) * hline

/-- A middle dot to the left of the pivot becomes a point strictly to the
left of both endpoints in the new chart. -/
theorem left_chart_order {xa xb xc xd : ℝ}
    (hab : xa < xb) (hbc : xb < xc) (hcd : xc < xd) :
    1 / (xb - xc) < 1 / (xa - xc) ∧
      1 / (xa - xc) < 0 ∧ 0 < 1 / (xd - xc) := by
  have ha : xa - xc < 0 := sub_neg.mpr (hab.trans hbc)
  have hb : xb - xc < 0 := sub_neg.mpr hbc
  refine ⟨?_, one_div_neg.mpr ha, one_div_pos.mpr (sub_pos.mpr hcd)⟩
  have hprod : 0 < (xb - xc) * (xa - xc) := mul_pos_of_neg_of_neg hb ha
  have hcancelA : 1 / (xa - xc) * ((xb - xc) * (xa - xc)) = xb - xc := by
    field_simp [ne_of_lt ha]
  have hcancelB : 1 / (xb - xc) * ((xb - xc) * (xa - xc)) = xa - xc := by
    field_simp [ne_of_lt hb]
  by_contra! h
  have hm := mul_le_mul_of_nonneg_right h hprod.le
  rw [hcancelA, hcancelB] at hm
  linarith

/-- A second dot of the pivot role to the right of that pivot appears to
the right of the right-hand endpoint. -/
theorem right_chart_order {xc xe xd : ℝ} (hce : xc < xe) (hed : xe < xd) :
    1 / (xd - xc) < 1 / (xe - xc) := by
  exact one_div_lt_one_div_of_lt (sub_pos.mpr hce) (sub_lt_sub_right hed xc)

/-- On a non-horizontal line, the order of any two ordinates is set by
the slope sign and the order of their abscissae. -/
theorem increasing_line_order {u v w z si sj sw sz : ℝ}
    (huv : u < v) (hwz : w < z) (hij : si < sj)
    (hw : (v - u) * (sw - si) = (w - u) * (sj - si))
    (hz : (v - u) * (sz - si) = (z - u) * (sj - si)) : sw < sz := by
  have hpos := mul_pos (sub_pos.mpr hwz) (sub_pos.mpr hij)
  have hscaled : 0 < (v - u) * (sz - sw) := by nlinarith
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))) hscaled

/-- Moving along a crossing line from the left to the right ray scales the
signed distance from the slope of the left-hand middle dot by a factor > 1. -/
theorem expansion {u v h si sj t : ℝ} (hu : h < u) (huv : u < v)
    (hline : (u - h) * (sj - t) = (v - h) * (si - t)) :
    ∃ r : ℝ, 1 < r ∧ sj - t = r * (si - t) := by
  have hd : 0 < u - h := sub_pos.mpr hu
  refine ⟨(v - h) / (u - h), (lt_div_iff₀ hd).2 (by linarith), ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hd)]
  simpa only [mul_comm (sj - t)] using hline

/-- An increasing crossing lies strictly above its middle dot's slope. -/
theorem increasing_cutoff {r si sj t : ℝ} (hr : 1 < r)
    (hline : sj - t = r * (si - t)) (hij : si < sj) : t < si := by
  have hp : 0 < (r - 1) * (si - t) := by nlinarith
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))) hp

/-- A decreasing crossing lies strictly below its middle dot's slope. -/
theorem decreasing_cutoff {r si sj t : ℝ} (hr : 1 < r)
    (hline : sj - t = r * (si - t)) (hij : sj < si) : si < t := by
  have hp : 0 < (r - 1) * (t - si) := by nlinarith
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))) hp

/-- At a fixed middle dot, every crossing with distinct endpoint slopes
increases a single real-valued quantity. -/
theorem cutoff_distance_strict {r si sj t : ℝ} (hr : 1 < r)
    (hline : sj - t = r * (si - t)) (hij : si ≠ sj) :
    |si - t| < |sj - t| := by
  have hzero : si - t ≠ 0 := by
    intro h
    apply hij
    simp only [h, mul_zero] at hline
    linarith
  rw [hline, abs_mul, abs_of_pos (by linarith : 0 < r)]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hr (abs_pos.mpr hzero)

/-- A closed chain of expansions has neither a minimum below every cutoff
nor a maximum above every cutoff. -/
theorem slopes_in_cutoff_interval {ι : Type*} (prev : ι → ι)
    (s t r : ι → ℝ) (low high : ℝ) (hlo : ∀ i, low ≤ t i)
    (hhi : ∀ i, t i ≤ high) (hr : ∀ i, 1 < r i)
    (hline : ∀ i, s i - t i = r i * (s (prev i) - t i))
    (imin imax : ι) (hmin : ∀ i, s imin ≤ s i) (hmax : ∀ i, s i ≤ s imax)
    (hsucc : Function.Surjective prev) : ∀ i, low ≤ s i ∧ s i ≤ high := by
  obtain ⟨j, hj⟩ := hsucc imin
  obtain ⟨k, hk⟩ := hsucc imax
  have hlow : low ≤ s imin := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr (hr j)) (sub_pos.mpr (h.trans_le (hlo j)))
    have he := hline j
    rw [hj] at he
    nlinarith [hmin j]
  have hhigh : s imax ≤ high := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr (hr k)) (sub_pos.mpr ((hhi k).trans_lt h))
    have he := hline k
    rw [hk] at he
    nlinarith [hmax k]
  exact fun i => ⟨hlow.trans (hmin i), (hmax i).trans hhigh⟩

#print axioms cross_chart_identity
#print axioms left_chart_order
#print axioms right_chart_order
#print axioms increasing_line_order
#print axioms expansion
#print axioms increasing_cutoff
#print axioms decreasing_cutoff
#print axioms cutoff_distance_strict
#print axioms slopes_in_cutoff_interval

end H2ReusedPencils
