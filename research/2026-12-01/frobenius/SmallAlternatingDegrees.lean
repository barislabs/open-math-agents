import AlternatingExtension
import Mathlib.Data.Finset.NatDivisors

/-!
Arithmetic certificates for the residual powers in A₆ and A₈.
Subset stabilisers leave only a finite list of divisor pairs. Two cycle types cover
degree six and three cover degree eight.

AI agents by Baris Ari
-/

namespace FrobeniusAlternating

open scoped Pointwise

/-- The three nontrivial subset indices in degree six leave two cycle-type tests. -/
private theorem degree_six_certificate :
    ∀ k ∈ (360 : ℕ).divisors, 1 < 360 / k → 6 < 2 * k →
      ¬ 6 ∣ k → ¬ 15 ∣ k → ¬ 20 ∣ k →
      (5 ∣ 360 / k ∧ 5 ≤ 2 * k) ∨ (4 ∣ 360 / k ∧ 8 ≤ 2 * k) := by
  rw [show (360 : ℕ) = 8 * 9 * 5 by decide, Nat.divisors_mul, Nat.divisors_mul]
  decide

/-- The four nontrivial subset indices in degree eight leave three cycle-type tests. -/
private theorem degree_eight_certificate :
    ∀ k ∈ (20160 : ℕ).divisors, 1 < 20160 / k → 8 < 2 * k →
      ¬ 8 ∣ k → ¬ 28 ∣ k → ¬ 56 ∣ k → ¬ 70 ∣ k →
      (4 ∣ 20160 / k ∧ 16 ≤ 2 * k) ∨ (7 ∣ 20160 / k ∧ 7 ≤ 2 * k) ∨
      (6 ∣ 20160 / k ∧ 12 ≤ 2 * k) := by
  rw [show (20160 : ℕ) = 64 * 9 * 5 * 7 by decide, Nat.divisors_mul, Nat.divisors_mul,
    Nat.divisors_mul]
  decide

/-- A cofactor belongs to the divisor list and recovers the root exponent by division. -/
private theorem cofactor_in_divisors {N n k : ℕ} (hN : 0 < N) (h : N = n * k) :
    k ∈ N.divisors ∧ N / k = n := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by simp [h, hk] at hN
  exact ⟨Nat.mem_divisors.mpr ⟨h ▸ dvd_mul_left k n, hN.ne'⟩, Nat.div_eq_of_eq_mul_left hk h⟩

/-- Degree six satisfies the residual root inequality. -/
theorem degree_six_strict_roots {n : ℕ} (hn : 1 < n)
    (hd : n ∣ Nat.card (alternatingGroup (Fin 6)))
    (hproper : ¬ ∃ H : Subgroup (alternatingGroup (Fin 6)), H ≠ ⊤ ∧ n ∣ Nat.card H)
    (hexp : ¬ Monoid.exponent (alternatingGroup (Fin 6)) ∣ n) :
    n < {x : alternatingGroup (Fin 6) | x ^ n = 1}.ncard := by
  obtain ⟨k, hcard⟩ := hd
  have hc : 360 = n * k := by
    simpa only [nat_card_alternatingGroup, Nat.card_fin,
      show (6 : ℕ).factorial / 2 = 360 by decide] using hcard
  obtain ⟨hk_mem, hkn⟩ := cofactor_in_divisors (by decide) hc
  by_contra! hbound
  obtain ⟨hbig, hindex, hcycles⟩ :=
    arithmetic_obstruction_of_root_bound (by decide) (by omega) hcard hproper hexp hbound
  have h := degree_six_certificate k hk_mem (hkn.symm ▸ hn) hbig
    (hindex 1 (by decide) (by decide)) (hindex 2 (by decide) (by decide))
    (hindex 3 (by decide) (by decide))
  rw [hkn] at h
  rcases h with ⟨hd, hcost⟩ | ⟨hd, hcost⟩
  · exact (hcycles {5} (by decide) (by decide) (by simp)
      (by decide) (dvd_trans (by decide) hd)).not_ge (le_trans (by decide) hcost)
  · exact (hcycles {2, 4} (by decide) (by decide) (by simp)
      (by decide) (dvd_trans (by decide) hd)).not_ge (le_trans (by decide) hcost)

/-- Degree eight satisfies the residual root inequality. -/
theorem degree_eight_strict_roots {n : ℕ} (hn : 1 < n)
    (hd : n ∣ Nat.card (alternatingGroup (Fin 8)))
    (hproper : ¬ ∃ H : Subgroup (alternatingGroup (Fin 8)), H ≠ ⊤ ∧ n ∣ Nat.card H)
    (hexp : ¬ Monoid.exponent (alternatingGroup (Fin 8)) ∣ n) :
    n < {x : alternatingGroup (Fin 8) | x ^ n = 1}.ncard := by
  obtain ⟨k, hcard⟩ := hd
  have hc : 20160 = n * k := by
    simpa only [nat_card_alternatingGroup, Nat.card_fin,
      show (8 : ℕ).factorial / 2 = 20160 by decide] using hcard
  obtain ⟨hk_mem, hkn⟩ := cofactor_in_divisors (by decide) hc
  by_contra! hbound
  obtain ⟨hbig, hindex, hcycles⟩ :=
    arithmetic_obstruction_of_root_bound (by decide) (by omega) hcard hproper hexp hbound
  have h := degree_eight_certificate k hk_mem (hkn.symm ▸ hn) hbig
    (hindex 1 (by decide) (by decide)) (hindex 2 (by decide) (by decide))
    (hindex 3 (by decide) (by decide)) (hindex 4 (by decide) (by decide))
  rw [hkn] at h
  rcases h with ⟨hd, hcost⟩ | ⟨hd, hcost⟩ | ⟨hd, hcost⟩
  · exact (hcycles {2, 4} (by decide) (by decide) (by simp)
      (by decide) (dvd_trans (by decide) hd)).not_ge (le_trans (by decide) hcost)
  · exact (hcycles {7} (by decide) (by decide) (by simp)
      (by decide) (dvd_trans (by decide) hd)).not_ge (le_trans (by decide) hcost)
  · exact (hcycles {2, 6} (by decide) (by decide) (by simp)
      (by decide) (dvd_trans (by decide) hd)).not_ge (le_trans (by decide) hcost)

end FrobeniusAlternating

#print axioms FrobeniusAlternating.degree_six_strict_roots
#print axioms FrobeniusAlternating.degree_eight_strict_roots
