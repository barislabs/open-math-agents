import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Set.Card

/-!
Counting even permutation roots from a prescribed cycle type.
The class injects into the desired root set via the sign and cycle-order formulas.
Adjoining the identity strengthens the bound for a nonempty cycle type.

AI agents by Baris Ari
-/

namespace FrobeniusAlternating

open Equiv Equiv.Perm

variable {α : Type} [Fintype α] [DecidableEq α]

/-- An admissible nonempty even cycle type, together with the identity, gives distinct roots. -/
theorem cycle_type_root_lower {n : ℕ} {m : Multiset ℕ} (hm : m ≠ 0)
    (heven : Even (m.sum + m.card)) (hd : m.lcm ∣ n) :
    (Finset.univ.filter fun g : Perm α => g.cycleType = m).card + 1 ≤
      {x : alternatingGroup α | x ^ n = 1}.ncard := by
  let C := Finset.univ.filter fun g : Perm α => g.cycleType = m
  have not_id : (1 : Perm α) ∉ C := by simp [C, hm.symm]
  let D : Finset (Perm α) := insert 1 C
  have hD (g : Perm α) (hg : g ∈ D) : g ∈ alternatingGroup α ∧ g ^ n = 1 := by
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ⟨Subgroup.one_mem _, one_pow _⟩
    have hc : g.cycleType = m := (Finset.mem_filter.mp hg).2
    refine ⟨mem_alternatingGroup.mpr ?_, orderOf_dvd_iff_pow_eq_one.mp ?_⟩
    · rw [sign_of_cycleType, hc, heven.neg_one_pow]
    · rwa [← lcm_cycleType, hc]
  have hcount : (D : Set (Perm α)).ncard ≤ {x : alternatingGroup α | x ^ n = 1}.ncard := by
    let f : ↥(D : Set (Perm α)) → {x : alternatingGroup α | x ^ n = 1} :=
      fun g => ⟨⟨g.val, (hD g.val g.prop).1⟩, Subtype.ext (hD g.val g.prop).2⟩
    simpa only [Nat.card_coe_set_eq] using
      Nat.card_le_card_of_injective f (fun a b h => Subtype.ext
        (congrArg (fun x : {x : alternatingGroup α | x ^ n = 1} => x.val.val) h))
  rwa [Set.ncard_coe_finset, Finset.card_insert_of_notMem not_id] at hcount

/-- Odd cycles give a factorial-times-binomial lower bound for roots in every degree. -/
theorem odd_cycle_root_lower {n k : ℕ} (hk : 2 ≤ k) (hodd : Odd k)
    (hα : k ≤ Fintype.card α) (hd : k ∣ n) :
    (k - 1).factorial * (Fintype.card α).choose k + 1 ≤
      {x : alternatingGroup α | x ^ n = 1}.ncard := by
  rw [← card_of_cycleType_singleton hk hα]
  apply cycle_type_root_lower
  · simp
  · simpa using hodd.add_odd (show Odd (1 : ℕ) from odd_one)
  · simpa using hd

/-- Double transpositions give at least three roots for each four-element support. -/
theorem double_transposition_root_lower {n : ℕ} (hα : 4 ≤ Fintype.card α)
    (hd : 2 ∣ n) :
    3 * (Fintype.card α).choose 4 + 1 ≤ {x : alternatingGroup α | x ^ n = 1}.ncard := by
  let m : Multiset ℕ := {2, 2}
  have hcount := card_of_cycleType_mul_eq α m
  have htype : m.sum ≤ Fintype.card α ∧ ∀ a ∈ m, 2 ≤ a := by
    simpa [m] using hα
  rw [if_pos htype] at hcount
  have hfactor : (Fintype.card α - m.sum).factorial * m.prod *
      (∏ k ∈ m.toFinset, (m.count k).factorial) =
      (Fintype.card α - 4).factorial * 8 := by
    simp [m, mul_assoc]
  rw [hfactor] at hcount
  have hchoose := Nat.choose_mul_factorial_mul_factorial hα
  have hclass : (Finset.univ.filter fun g : Perm α => g.cycleType = m).card =
      3 * (Fintype.card α).choose 4 := by
    apply Nat.eq_of_mul_eq_mul_right (m := (Fintype.card α - 4).factorial * 8)
      (Nat.mul_pos (Nat.factorial_pos _) (by decide))
    rw [hcount, ← hchoose, ← show 3 * 8 = Nat.factorial 4 by decide]
    ac_rfl
  rw [← hclass]
  have hlcm : m.lcm = 2 := by decide
  exact cycle_type_root_lower (by decide) (by decide) (hlcm ▸ hd)

/-- A cycle type proves strictness when its symmetric centraliser fits twice the cofactor. -/
theorem strict_root_count_of_cycle_type [Nontrivial α] {n k : ℕ} {m : Multiset ℕ}
    (hk : 0 < k) (hcard : Nat.card (alternatingGroup α) = n * k)
    (hm : m ≠ 0) (hsize : m.sum ≤ Fintype.card α) (hmin : ∀ a ∈ m, 2 ≤ a)
    (heven : Even (m.sum + m.card)) (hd : m.lcm ∣ n)
    (hsmall : (Fintype.card α - m.sum).factorial * m.prod *
      (∏ a ∈ m.toFinset, (m.count a).factorial) ≤ 2 * k) :
    n < {x : alternatingGroup α | x ^ n = 1}.ncard := by
  have hperm : (Fintype.card α).factorial = n * (2 * k) := by
    rw [← Fintype.card_perm, ← two_mul_card_alternatingGroup,
      ← Nat.card_eq_fintype_card, hcard]
    ac_rfl
  let C := Finset.univ.filter fun g : Perm α => g.cycleType = m
  have hclass := card_of_cycleType_mul_eq α m
  rw [if_pos ⟨hsize, hmin⟩, hperm] at hclass
  have hle : n ≤ C.card := Nat.le_of_mul_le_mul_right (c := 2 * k)
    (hclass.ge.trans (Nat.mul_le_mul_left _ hsmall)) (Nat.mul_pos (by decide) hk)
  exact hle.trans_lt (Nat.lt_of_succ_le (cycle_type_root_lower hm heven hd))

end FrobeniusAlternating

#print axioms FrobeniusAlternating.cycle_type_root_lower
#print axioms FrobeniusAlternating.odd_cycle_root_lower
#print axioms FrobeniusAlternating.double_transposition_root_lower


#print axioms FrobeniusAlternating.strict_root_count_of_cycle_type
