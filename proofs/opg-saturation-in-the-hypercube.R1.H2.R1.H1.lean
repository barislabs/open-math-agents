import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H2_R1

/-!
AI agents by Baris Ari

Add C before normalising by 2^n. The resulting sequence is nonnegative
and decreasing. The normalised correction C/2^n tends to zero.
-/

open Filter
open scoped Topology

/-- A uniformly bounded additive defect in the doubling recurrence allows a limit. -/
theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1.H1 := by
  intro s C hs
  let f (n : ℕ) : ℝ := ((s n : ℝ) + C) / 2 ^ n
  have hf : Antitone f := antitone_nat_of_succ_le fun n => by
    have hh : (s (n + 1) : ℝ) ≤ 2 * (s n : ℝ) + C := by exact_mod_cast hs n
    change ((s (n + 1) : ℝ) + C) / 2 ^ (n + 1) ≤ ((s n : ℝ) + C) / 2 ^ n
    rw [pow_succ, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hbelow : BddBelow (Set.range f) :=
    ⟨0, fun _ ⟨n, hn⟩ => hn ▸ (by dsimp [f]; positivity)⟩
  have hC : Tendsto (fun n : ℕ => (C : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (C : ℝ)
  refine ⟨⨅ n, f n, ?_⟩
  convert (tendsto_atTop_ciInf hf hbelow).sub hC using 2
  · simp [f, div_eq_mul_inv, add_mul, inv_pow]
  · simp
