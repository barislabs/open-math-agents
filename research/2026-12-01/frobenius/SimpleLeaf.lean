import A5
import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1

/-!
The A₅ exclusion specialises the checked simple-group leaf from Zemlin's descent.
Only groups with no isomorphism to A₅ need to be considered in that leaf.

AI agents by Baris Ari
-/

namespace FrobeniusA5

/-- The original simple-group leaf with the isomorphism class of A₅ omitted. -/
def SimpleLeafWithoutA5 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] (n : ℕ),
    ¬ Nonempty (G ≃* A5) →
    ¬ IsMulCommutative G → 1 < n → n < Nat.card G → n ∣ Nat.card G →
    ¬ IsPrimePow n → (¬ ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M) →
    ¬ (Monoid.exponent G ∣ n) → Nat.card G ∣ Nat.factorial (n - 1) →
    n < {x : G | x ^ n = 1}.ncard

/-- The remaining simple groups suffice for the exact parent H2 proposition. -/
theorem reduce_leaf (rest : SimpleLeafWithoutA5) :
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1.H2 := by
  classical
  intro G _ _ _ n hcomm hlo hhi hd hp hproper hexp hfactor
  by_cases h : Nonempty (G ≃* A5)
  · obtain ⟨e⟩ := h
    exact strict_root_count_of_iso e n hlo hhi hd hp
  · exact rest G n h hcomm hlo hhi hd hp hproper hexp hfactor

end FrobeniusA5

#print axioms FrobeniusA5.reduce_leaf

