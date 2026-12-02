import OMAReductions.R_oeis_a375204_R1_H2_R1

/-!
Credit: AI agents by Baris Ari (@barislabs)

For an input below 43, every coordinate in a three-square representation
has absolute value at most 6. The finite check finds a first coordinate
below 3, or rules out all representations.
-/

namespace OMA.A375204Initial

open OMA.S_oeis_a375204

set_option maxRecDepth 2048 in
/-- In the required interval, a bounded representation either has a small witness or is absent. -/
private theorem finite_check (n : Fin 43) :
    (∃ x : Fin 3, ∃ y z : Fin 7, n.val = x.val ^ 2 + y.val ^ 2 + z.val ^ 2) ∨
      ¬ (∃ x y z : Fin 7, n.val = x.val ^ 2 + y.val ^ 2 + z.val ^ 2) := by
  fin_cases n <;> decide

/-- A coordinate whose square is below 43 is strictly below 7. -/
private theorem coordinate_bound (v : ℕ) (hv : v ^ 2 < 43) : v < 7 := by
  contrapose! hv
  exact (by decide : 43 ≤ 7 ^ 2).trans (Nat.pow_le_pow_left hv 2)

end OMA.A375204Initial

open OMA.S_oeis_a375204 OMA.A375204Initial in
/-- The first 43 inputs have least coordinate strictly below three. -/
theorem OMA.solution : OMA.R_oeis_a375204_R1_H2_R1.H1 := by
  classical
  intro n hn
  rcases finite_check ⟨n, hn⟩ with ⟨x, y, z, hxyz⟩ | hnone
  · have hw : ∃ u v : ℤ, (n : ℤ) = (x.val : ℤ) ^ 2 + u ^ 2 + v ^ 2 :=
      ⟨y.val, z.val, by exact_mod_cast hxyz⟩
    have h : ∃ x : ℕ, ∃ y z : ℤ, (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 :=
      ⟨x.val, hw⟩
    unfold a
    rw [dif_pos h]
    exact_mod_cast (Nat.find_min' h hw).trans_lt x.isLt
  · unfold a
    split_ifs with h
    · obtain ⟨x, y, z, hxyz⟩ := h
      have he : n = x ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 := by
        exact_mod_cast (show (n : ℤ) = (x : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 +
            (z.natAbs : ℤ) ^ 2 by
          simpa only [Int.natCast_natAbs, sq_abs] using hxyz)
      exact (hnone ⟨⟨x, coordinate_bound _ (by omega)⟩, ⟨y.natAbs, coordinate_bound _ (by omega)⟩,
        ⟨z.natAbs, coordinate_bound _ (by omega)⟩, he⟩).elim
    · decide
