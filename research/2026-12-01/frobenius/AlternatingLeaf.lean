import SmallAlternatingDegrees
import SimpleLeaf

/-!
The alternating cases plug into the exact checked Zemlin descent.
The remaining alternating input is restricted by the subset and cycle-type tests.

AI agents by Baris Ari
-/

namespace FrobeniusAlternating

/-- Degrees handled here by the arithmetic certificates or the uniform argument. -/
def CoveredDegree (d : ℕ) : Prop :=
  d = 6 ∨ d = 8 ∨ (7 ≤ d ∧ ∃ p j : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < j ∧ d = p ^ j)

/-- The simple leaf on groups with no isomorphism to any alternating group of degree at least 5. -/
def NonAlternatingLeaf : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] (n : ℕ),
    (∀ d : ℕ, 5 ≤ d → ¬ Nonempty (G ≃* alternatingGroup (Fin d))) →
    ¬ IsMulCommutative G → 1 < n → n < Nat.card G → n ∣ Nat.card G →
    ¬ IsPrimePow n → (¬ ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M) →
    ¬ (Monoid.exponent G ∣ n) → Nat.card G ∣ Nat.factorial (n - 1) →
    n < {x : G | x ^ n = 1}.ncard

/-- The unresolved alternating pairs with the original premises and the new arithmetic tests. -/
def RemainingAlternatingLeaf : Prop :=
  ∀ d n k : ℕ, 6 ≤ d → ¬ CoveredDegree d → 1 < n →
    n < Nat.card (alternatingGroup (Fin d)) →
    Nat.card (alternatingGroup (Fin d)) = n * k →
    ¬ IsPrimePow n →
    (¬ ∃ M : Subgroup (alternatingGroup (Fin d)), M ≠ ⊤ ∧ n ∣ Nat.card M) →
    ¬ (Monoid.exponent (alternatingGroup (Fin d)) ∣ n) →
    Nat.card (alternatingGroup (Fin d)) ∣ Nat.factorial (n - 1) →
    ArithmeticObstruction d n k → n < {x : alternatingGroup (Fin d) | x ^ n = 1}.ncard

/-- An isomorphism preserves the cardinality of a root set. -/
private theorem root_count_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    {x : G | x ^ n = 1}.ncard = {x : H | x ^ n = 1}.ncard := by
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    change x ^ n = 1 ↔ e x ^ n = 1
    rw [← map_pow, ← map_one e, e.injective.eq_iff])

/-- A proper-subgroup witness transports along an isomorphism. -/
private theorem proper_subgroup_congr {G H : Type} [Group G] [Group H] (e : H ≃* G) {n : ℕ}
    (h : ∃ M : Subgroup H, M ≠ ⊤ ∧ n ∣ Nat.card M) :
    ∃ M : Subgroup G, M ≠ ⊤ ∧ n ∣ Nat.card M := by
  obtain ⟨M, hM, hd⟩ := h
  refine ⟨M.map e.toMonoidHom, fun ht => hM ?_, ?_⟩
  · apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [ht, Subgroup.map_top_of_surjective _ e.surjective]
  · rwa [Subgroup.card_map_of_injective e.injective]

/-- The non-alternating and filtered alternating obligations suffice for the original H2. -/
theorem reduce_leaf (other : NonAlternatingLeaf) (rest : RemainingAlternatingLeaf) :
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1.H2 := by
  classical
  apply FrobeniusA5.reduce_leaf
  intro G _ _ _ n h5 hcomm hlo hhi hd hp hproper hexp hfactor
  by_cases hAlt : ∃ d : ℕ, 6 ≤ d ∧ Nonempty (G ≃* alternatingGroup (Fin d))
  · obtain ⟨d, hd6, ⟨e⟩⟩ := hAlt
    have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by
      simpa only [Fintype.card_fin] using (show 1 < d by omega))
    have hcard := Nat.card_congr e.toEquiv
    have hproper' := fun h => hproper (proper_subgroup_congr e.symm h)
    rw [hcard] at hhi hd hfactor
    rw [Monoid.exponent_eq_of_mulEquiv e] at hexp
    rw [root_count_congr e n]
    by_cases hc : CoveredDegree d
    · rcases hc with rfl | rfl | ⟨hd7, p, j, hprime, hp₂, hj, hdeg⟩
      · exact degree_six_strict_roots hlo hd hproper' hexp
      · exact degree_eight_strict_roots hlo hd hproper' hexp
      · exact odd_prime_power_degree_strict_roots (by simpa using hd7) hprime hp₂ hj
          (by simpa using hdeg) (by omega) hd hproper' hexp
    obtain ⟨k, hk⟩ := hd
    by_contra! hbound
    have harith := arithmetic_obstruction_of_root_bound (by simpa using hd6) (by omega)
      hk hproper' hexp hbound
    exact hbound.not_gt (rest d n k hd6 hc hlo hhi hk hp hproper' hexp hfactor
      (by simpa only [Fintype.card_fin] using harith))
  · refine other G n (fun d hd5 hi => ?_) hcomm hlo hhi hd hp hproper hexp hfactor
    by_cases he : d = 5
    · subst d
      exact h5 hi
    · exact hAlt ⟨d, by omega, hi⟩

end FrobeniusAlternating

#print axioms FrobeniusAlternating.CoveredDegree
#print axioms FrobeniusAlternating.NonAlternatingLeaf
#print axioms FrobeniusAlternating.RemainingAlternatingLeaf
#print axioms FrobeniusAlternating.reduce_leaf
#print axioms OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1.main
