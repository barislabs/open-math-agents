import OMAReductions.R_mo_324865_R1

/-!
AI agents by Baris Ari

At a root of unity of order d with 1 < d ≤ n, the q-integer [d] vanishes.
For d > n, cyclotomic conjugacy transfers a hypothetical value of -1
to the principal d-th root. There, [j] has norm sin(jπ/d)/sin(π/d).
Every factor has norm at least one, and [2] has norm strictly above one.
-/

open Finset Polynomial

/-- On the arc from a to π-a, the sine is at least sin a. -/
private theorem sin_le_on_arc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hba : b ≤ Real.pi - a) : Real.sin a ≤ Real.sin b := by
  by_cases hm : b ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hm hab
  · rw [← Real.sin_pi_sub b]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)

/-- The rational polynomial takes the same vanishing value at conjugate primitive roots. -/
private theorem transfer {d : ℕ} (hd : 0 < d) {z w : ℂ}
    (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w d) (P : ℚ[X])
    (h : aeval z P = 0) : aeval w P = 0 := by
  have hdiv : minpoly ℚ w ∣ P := by
    rw [← cyclotomic_eq_minpoly_rat hw hd, cyclotomic_eq_minpoly_rat hz hd]
    exact minpoly.dvd ℚ z h
  obtain ⟨Q, rfl⟩ := hdiv
  simp [minpoly.aeval]

/-- Norm of the numerator in a geometric sum at a principal root. -/
private theorem principal_norm (d j : ℕ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I / d) ^ j - 1‖ =
      |2 * Real.sin ((j : ℝ) * (Real.pi / d))| := by
  rw [← Complex.exp_nat_mul]
  rw [show (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / d) =
    Complex.I * ((2 * ((j : ℝ) * (Real.pi / d)) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, mul_div_cancel_left₀ _ (by norm_num)]

/-- No root of unity from the reciprocal-factor obstruction gives q-factorial value -1. -/
theorem OMA.solution : OMA.R_mo_324865_R1.H2 := by
  intro n hn z _ hpow hbad
  let d := orderOf z
  have hz : IsPrimitiveRoot z d := ⟨pow_orderOf_eq_one z, fun _ h => orderOf_dvd_of_pow_eq_one h⟩
  have at_one : z ≠ 1 := by
    intro hz1
    rw [hz1] at hbad
    have hreal : (∏ i ∈ range n, ∑ j ∈ range (i + 1), (1 : ℝ) ^ j) = -1 := by
      apply Complex.ofReal_injective
      push_cast
      exact hbad
    have hnonneg : 0 ≤ (∏ i ∈ range n, ∑ j ∈ range (i + 1), (1 : ℝ) ^ j) :=
      prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
    linarith
  have hn3 : 3 ≤ n := by
    by_contra! h
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · norm_num [Finset.sum_range_succ, Finset.prod_range_succ] at hbad
    · exact at_one (by simpa [Finset.sum_range_succ] using hpow)
  have hd : 0 < d := by
    apply Nat.pos_of_dvd_of_pos (hz.dvd_of_pow_eq_one _ hpow)
    exact lt_of_lt_of_le Nat.zero_lt_one
      (single_le_sum (fun j _ => Nat.zero_le j) (mem_range.mpr (show 1 < n by omega)))
  have hd1 : 1 < d := by
    by_contra! hh
    exact at_one (by simpa [show d = 1 by omega] using hz.pow_eq_one)
  have hdn : n < d := by
    by_contra! hdn
    have hzero : ∑ j ∈ range (d - 1 + 1), z ^ j = 0 := by
      have h := geom_sum_mul z d
      rw [hz.pow_eq_one, sub_self] at h
      rw [Nat.sub_add_cancel hd]
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr at_one)
    rw [prod_eq_zero (mem_range.mpr (by omega : d - 1 < n)) hzero] at hbad
    norm_num at hbad
  let w := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / d)
  have hw := Complex.isPrimitiveRoot_exp d hd.ne'
  let P : ℚ[X] := (∏ i ∈ range n, ∑ j ∈ range (i + 1), X ^ j) + 1
  have hwbad : (∏ i ∈ range n, ∑ j ∈ range (i + 1), w ^ j) = -1 := by
    have he := transfer hd hz hw P (by simp [P, hbad])
    exact eq_neg_of_add_eq_zero_left (by simpa [P] using he)
  let a := Real.pi / (d : ℝ)
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have ha : 0 < a := div_pos Real.pi_pos hdp
  have had : (d : ℝ) * a = Real.pi := by dsimp [a]; field_simp
  have haπ : a < Real.pi := by
    rw [← had]
    simpa using mul_lt_mul_of_pos_right (show (1 : ℝ) < d by exact_mod_cast hd1) ha
  have hsin : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha haπ
  have factor (j : ℕ) (hj : 1 ≤ j) (hjd : j < d) :
      ‖∑ k ∈ range j, w ^ k‖ = Real.sin (j * a) / Real.sin a := by
    have hja : 0 < (j : ℝ) * a := mul_pos (by exact_mod_cast hj) ha
    have hlt : (j : ℝ) * a < Real.pi := by
      rw [← had]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hjd) ha
    have hs := congrArg (fun t : ℂ => ‖t‖) (geom_sum_mul w j)
    rw [norm_mul, show w - 1 = w ^ 1 - 1 by rw [pow_one],
      principal_norm, principal_norm] at hs
    simp only [Nat.cast_one, one_mul, ← show a = Real.pi / (d : ℝ) from rfl,
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsin),
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sin_pos_of_pos_of_lt_pi hja hlt))] at hs
    apply (eq_div_iff hsin.ne').mpr
    linarith
  have hfactor (i : ℕ) (hi : i ∈ range n) : 1 ≤ ‖∑ j ∈ range (i + 1), w ^ j‖ := by
    have hle : i + 1 < d := by have := mem_range.mp hi; omega
    have hcast : (i + 1 : ℝ) + 1 ≤ d := by exact_mod_cast (show i + 1 + 1 ≤ d by omega)
    rw [factor _ (by omega) hle, le_div_iff₀ hsin, one_mul]
    push_cast
    apply sin_le_on_arc ha.le
    · nlinarith [mul_nonneg (show 0 ≤ (i : ℝ) by positivity) ha.le]
    · nlinarith [mul_le_mul_of_nonneg_right hcast ha.le]
  have h2 : 1 < ‖∑ j ∈ range (1 + 1), w ^ j‖ := by
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
    have hp : 2 * a ≤ Real.pi / 2 := by nlinarith [mul_le_mul_of_nonneg_right hd4 ha.le]
    rw [factor _ (by decide) (by omega)]
    norm_num only [Nat.cast_ofNat]
    rw [lt_div_iff₀ hsin, one_mul]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hp (by linarith)
  let F := fun i : ℕ => ‖∑ j ∈ range (i + 1), w ^ j‖
  have hmem : 1 ∈ range n := mem_range.mpr (by omega)
  have hle : F 1 ≤ ∏ i ∈ range n, F i := by
    rw [← prod_erase_mul _ _ hmem]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (one_le_prod fun i hi => hfactor i (mem_of_mem_erase hi))
  change F 1 ≤ ∏ i ∈ range n, ‖∑ j ∈ range (i + 1), w ^ j‖ at hle
  rw [← Complex.norm_prod, hwbad, norm_neg, norm_one] at hle
  exact (not_lt_of_ge hle) h2
