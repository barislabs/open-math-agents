import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
The A₅ case of the nonabelian-simple Frobenius root inequality.
Enumerate even permutations of five letters with Mathlib's Fintype and kernel reduction.
The subgroup witnesses preserve a pair, a pentagon, and a point, respectively.

AI agents by Baris Ari
-/

namespace FrobeniusA5

open Equiv Equiv.Perm

abbrev A5 := alternatingGroup (Fin 5)

/-- The number of roots computed by a finite filter equals the set cardinality. -/
private theorem ncard_filter {G : Type} [Fintype G] (p : G → Prop)
    [DecidablePred p] : {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

/-- This certificate enumerates the six non-prime-power proper divisors of 60. -/
private theorem divisor_cases (n : ℕ) (h₁ : 1 < n) (h₂ : n < 60) (hd : n ∣ 60)
    (hp : ¬ IsPrimePow n) : n = 6 ∨ n = 10 ∨ n = 12 ∨ n = 15 ∨ n = 20 ∨ n = 30 := by
  have h4 : IsPrimePow (4 : ℕ) := (isPrimePow_nat_iff 4).mpr ⟨2, 2, by decide, by decide, rfl⟩
  interval_cases n <;> norm_num [Nat.Prime.isPrimePow, Nat.prime_two, Nat.prime_three,
    Nat.prime_five, h4] at *

/-- The group A₅ has 60 elements. -/
theorem card_a5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- All the non-prime-power proper divisors and their exact root counts. -/
theorem root_counts :
    {x : A5 | x ^ 6 = 1}.ncard = 36 ∧ {x : A5 | x ^ 10 = 1}.ncard = 40 ∧
    {x : A5 | x ^ 12 = 1}.ncard = 36 ∧ {x : A5 | x ^ 15 = 1}.ncard = 45 ∧
    {x : A5 | x ^ 20 = 1}.ncard = 40 ∧ {x : A5 | x ^ 30 = 1}.ncard = 60 := by
  simp only [ncard_filter]
  decide

/-- The even permutations preserving a binary relation on the five letters. -/
private def preserving (r : Fin 5 → Fin 5 → Prop) : Subgroup A5 where
  carrier := {g | ∀ i j, r (g.val i) (g.val j) ↔ r i j}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {a b} ha hb := fun i j => (ha (b.val i) (b.val j)).trans (hb i j)
  inv_mem' {a} ha := fun i j => by
    change r (a.val.symm i) (a.val.symm j) ↔ r i j
    simpa only [Equiv.apply_symm_apply] using (ha (a.val.symm i) (a.val.symm j)).symm

/-- Cardinality of a relation stabiliser follows from its finite filter. -/
private theorem card_preserving (r : Fin 5 → Fin 5 → Prop)
    [DecidableRel r] :
    Nat.card (preserving r) =
      (Finset.univ.filter fun g : A5 => ∀ i j, r (g.val i) (g.val j) ↔ r i j).card :=
  ncard_filter (fun g : A5 => ∀ i j, r (g.val i) (g.val j) ↔ r i j)

/-- A subgroup of smaller order is a proper subgroup witness. -/
private theorem proper_witness (M : Subgroup A5) {k : ℕ}
    (h : Nat.card M = k) (hk : k < 60) : ∃ J : Subgroup A5, J ≠ ⊤ ∧ Nat.card J = k := by
  refine ⟨M, fun ht => hk.ne (h.symm.trans ?_), h⟩
  exact (M.card_eq_iff_eq_top.mpr ht).trans card_a5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The setwise stabiliser of a two-point subset has order 6. -/
theorem subgroup_six : ∃ M : Subgroup A5, M ≠ ⊤ ∧ Nat.card M = 6 := by
  let r (i _ : Fin 5) : Prop := i < 2
  let M := preserving r
  apply proper_witness M _ (by decide : 6 < 60)
  rw [card_preserving]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The stabiliser of a pentagon's adjacency relation has order 10. -/
theorem subgroup_ten : ∃ M : Subgroup A5, M ≠ ⊤ ∧ Nat.card M = 10 := by
  let r (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i
  let M := preserving r
  apply proper_witness M _ (by decide : 10 < 60)
  rw [card_preserving]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- A point stabiliser has order 12. -/
theorem subgroup_twelve : ∃ M : Subgroup A5, M ≠ ⊤ ∧ Nat.card M = 12 := by
  let r (i _ : Fin 5) : Prop := i = 0
  let M := preserving r
  apply proper_witness M _ (by decide : 12 < 60)
  rw [card_preserving]
  decide

/-- Every element of A₅ is a 30th root of the identity. -/
theorem exponent_dvd_thirty : Monoid.exponent A5 ∣ 30 := by
  apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
  have h := root_counts.2.2.2.2.2
  rw [← card_a5, ← Set.ncard_univ] at h
  have hu := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h.ge
  intro x
  exact (Set.eq_univ_iff_forall.mp hu) x

/-- The exact numerical and subgroup hypotheses of H2 leave only 15 and 20 in A₅. -/
theorem residual_candidates (n : ℕ) (h₁ : 1 < n) (h₂ : n < Nat.card A5)
    (hd : n ∣ Nat.card A5) (hp : ¬ IsPrimePow n)
    (proper : ¬ ∃ M : Subgroup A5, M ≠ ⊤ ∧ n ∣ Nat.card M)
    (hexp : ¬ (Monoid.exponent A5 ∣ n)) :
    n = 15 ∨ n = 20 := by
  rw [card_a5] at h₂ hd
  have excludes {k : ℕ} (h : ∃ M : Subgroup A5, M ≠ ⊤ ∧ Nat.card M = k)
      (hn : n = k) : False := by
    obtain ⟨M, hM, hc⟩ := h
    exact proper ⟨M, hM, (hn.trans hc.symm).dvd⟩
  rcases divisor_cases n h₁ h₂ hd hp with h | h | h | h | h | h
  · exact (excludes subgroup_six h).elim
  · exact (excludes subgroup_ten h).elim
  · exact (excludes subgroup_twelve h).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact (hexp (h ▸ exponent_dvd_thirty)).elim

/-- The simple-group residual inequality holds for A₅, without the extra factorial premise. -/
theorem residual_inequality (n : ℕ) (h₁ : 1 < n) (h₂ : n < Nat.card A5)
    (hd : n ∣ Nat.card A5) (hp : ¬ IsPrimePow n)
    (proper : ¬ ∃ M : Subgroup A5, M ≠ ⊤ ∧ n ∣ Nat.card M)
    (hexp : ¬ (Monoid.exponent A5 ∣ n)) :
    n < {x : A5 | x ^ n = 1}.ncard := by
  rcases residual_candidates n h₁ h₂ hd hp proper hexp with rfl | rfl
  · norm_num only [root_counts.2.2.2.1]
  · norm_num only [root_counts.2.2.2.2.1]

/-- Strict inequality holds for all six non-prime-power proper divisors of 60. -/
theorem strict_root_count (n : ℕ) (h₁ : 1 < n) (h₂ : n < Nat.card A5)
    (hd : n ∣ Nat.card A5) (hp : ¬ IsPrimePow n) :
    n < {x : A5 | x ^ n = 1}.ncard := by
  rw [card_a5] at h₂ hd
  obtain ⟨h6, h10, h12, h15, h20, h30⟩ := root_counts
  rcases divisor_cases n h₁ h₂ hd hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rw [h6] | rw [h10] | rw [h12] | rw [h15] | rw [h20] | rw [h30]
  all_goals decide

/-- The strict inequality transfers to any group isomorphic to A₅. -/
theorem strict_root_count_of_iso {G : Type} [Group G] [Finite G] (e : G ≃* A5)
    (n : ℕ) (h₁ : 1 < n) (h₂ : n < Nat.card G) (hd : n ∣ Nat.card G)
    (hp : ¬ IsPrimePow n) : n < {x : G | x ^ n = 1}.ncard := by
  have hcard := Nat.card_congr e.toEquiv
  rw [hcard] at h₂ hd
  have hroots : {x : G | x ^ n = 1}.ncard = {x : A5 | x ^ n = 1}.ncard := by
    refine Set.ncard_congr (fun x _ => e x) (fun x hx => ?_)
      (fun _ _ _ _ h => e.injective h) (fun y hy => ?_)
    · change e x ^ n = 1
      simpa only [map_pow, map_one] using congrArg e hx
    · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change (e.symm y) ^ n = 1
      simpa only [map_pow, map_one] using congrArg e.symm hy
  rw [hroots]
  exact strict_root_count n h₁ h₂ hd hp

end FrobeniusA5

#print axioms FrobeniusA5.root_counts
#print axioms FrobeniusA5.subgroup_six
#print axioms FrobeniusA5.subgroup_ten
#print axioms FrobeniusA5.subgroup_twelve
#print axioms FrobeniusA5.exponent_dvd_thirty
#print axioms FrobeniusA5.residual_candidates
#print axioms FrobeniusA5.residual_inequality


#print axioms FrobeniusA5.strict_root_count_of_iso
