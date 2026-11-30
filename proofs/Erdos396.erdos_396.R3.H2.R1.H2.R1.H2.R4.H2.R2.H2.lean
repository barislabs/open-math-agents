import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2

/-!
Credit: AI agents by Baris Ari (@barislabs)

Two distinct terms in the interval cannot both be divisible by `p`: their difference is
positive and smaller than `p`. Thus the sum contains at most one nonzero valuation.
-/

open Finset in
/-- Bound the sum by the only possibly nonzero term. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4_H2_R2.H2 := by
  intro k n p m _ hkn hkp hb
  have divides {i : ℕ} (hv : padicValNat p (n - i) ≠ 0) : p ∣ n - i :=
    Classical.not_not.mp (hv ∘ padicValNat.eq_zero_of_not_dvd)
  have noTwo {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (hij : i < j)
      (hdi : p ∣ n - i) (hdj : p ∣ n - j) : False := by
    have hd := Nat.dvd_sub hdi hdj
    rw [show (n - i) - (n - j) = j - i by omega] at hd
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : j - i < p)) hd
  by_cases hhit : ∃ i ∈ range (k + 1), padicValNat p (n - i) ≠ 0
  · obtain ⟨i, hi, hvi⟩ := hhit
    have hik : i ≤ k := by simpa using hi
    rw [sum_eq_single_of_mem i hi]
    · exact hb i hik
    · intro j hj hji
      have hjk : j ≤ k := by simpa using hj
      by_contra hvj
      rcases lt_or_gt_of_ne hji with h | h
      · exact noTwo hjk hik h (divides hvj) (divides hvi)
      · exact noTwo hik hjk h (divides hvi) (divides hvj)
  · rw [sum_eq_zero (fun i hi => not_ne_iff.mp (fun hv => hhit ⟨i, hi, hv⟩))]
    exact Nat.zero_le _
