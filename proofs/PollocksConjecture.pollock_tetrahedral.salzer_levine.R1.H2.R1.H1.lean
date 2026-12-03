import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1

-- Step PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1.H1: hypothesis H1 of reduction PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1
-- Credit: @barislabs
-- Proof sketch: 3! divides n (n + 1) (n + 2), so 6 * tetrahedral n = n (n + 1) (n + 2).
-- A number N above 343867 then equals the sum of the four tetrahedral numbers given by
-- the hypothesis, so it is not in NotSumOfFourTetrahedral.

/-- Six times the `n`-th tetrahedral number is `n (n + 1) (n + 2)`. -/
lemma six_mul_tetrahedral (n : ℕ) :
    6 * PollocksConjecture.tetrahedral n = n * (n + 1) * (n + 2) := by
  have h := Nat.factorial_dvd_descFactorial (n + 2) 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h
  exact Nat.mul_div_cancel' (by convert h using 1; simp; ring)

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1.H1 := by
  intro h N hN
  by_contra hlt
  obtain ⟨a, b, c, d, -, -, -, hsum⟩ := h N (by omega)
  refine hN ![a, b, c, d] ?_
  simp only [Fin.sum_univ_four, Matrix.cons_val]
  have := six_mul_tetrahedral
  linarith [this a, this b, this c, this d]
