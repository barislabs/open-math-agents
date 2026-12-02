import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-! Assigning distinct auxiliary witness secants to all prescribed ends,
once each end has enough choices and a secant has bounded capacity.
Research by AI agents by Baris Ari. -/

namespace H2ExteriorWitnessMatching

open scoped Classical

/-- An incidence count verifies Hall's condition when each slot has at
least `k` choices and every candidate serves at most `k` slots. -/
theorem assign_distinct {Slot Candidate : Type*} [Fintype Slot] [DecidableEq Candidate]
    (choices : Slot → Finset Candidate) (k : ℕ) (hk : 0 < k)
    (enough : ∀ i, k ≤ (choices i).card)
    (capacity : ∀ a, (Finset.univ.filter fun i => a ∈ choices i).card ≤ k) :
    ∃ f : Slot → Candidate, Function.Injective f ∧ ∀ i, f i ∈ choices i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp
  intro s
  let available := s.biUnion choices
  let eligible (i : Slot) (a : Candidate) := a ∈ choices i
  have left (i : Slot) (hi : i ∈ s) : k ≤ (available.bipartiteAbove eligible i).card := by
    have same : available.bipartiteAbove eligible i = choices i := by
      ext a
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, h⟩, h⟩⟩
    simpa [same] using enough i
  have right (a : Candidate) (_ : a ∈ available) : (s.bipartiteBelow eligible a).card ≤ k := by
    refine le_trans (Finset.card_le_card ?_) (capacity a)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have count := Finset.card_nsmul_le_card_nsmul (R := ℕ) eligible left right
  have product : s.card * k ≤ available.card * k := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using count
  exact Nat.le_of_mul_le_mul_right product hk

/-- Replicating each slot `t` times assigns several distinct witnesses to
each original slot. The assignment remains injective across all slots. -/
theorem assign_multiple {Slot Candidate : Type*} [Fintype Slot] [DecidableEq Candidate]
    (choices : Slot → Finset Candidate) (k t : ℕ) (hk : 0 < k) (ht : 0 < t)
    (enough : ∀ i, k * t ≤ (choices i).card)
    (capacity : ∀ a, (Finset.univ.filter fun i => a ∈ choices i).card ≤ k) :
    ∃ f : Slot × Fin t → Candidate, Function.Injective f ∧ ∀ i, f i ∈ choices i.1 := by
  classical
  refine assign_distinct (fun (i : Slot × Fin t) => choices i.1) (k * t) (Nat.mul_pos hk ht)
    (fun i => enough i.1) ?_
  intro a
  have same : (Finset.univ.filter fun i : Slot × Fin t => a ∈ choices i.1) =
      (Finset.univ.filter fun i => a ∈ choices i) ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext i
    simp
  rw [same, Finset.card_product]
  simpa using Nat.mul_le_mul_right t (capacity a)

/-- Two marked points on a four-point carrier leave at most two other
points available as centres. -/
theorem carrier_capacity {Point : Type*} [DecidableEq Point]
    (carrier anchors : Finset Point) (small : carrier.card ≤ 4)
    (two : 2 ≤ (carrier ∩ anchors).card) : (carrier \ anchors).card ≤ 2 := by
  have balance := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left (s₁ := carrier) (s₂ := anchors))
  rw [Finset.sdiff_inter_self_left] at balance
  omega

#print axioms assign_distinct
#print axioms assign_multiple
#print axioms carrier_capacity

end H2ExteriorWitnessMatching
