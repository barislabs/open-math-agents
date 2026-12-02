import H2NeighbourTranslations

/-! Weighted neighbour translations and their pencil sums. Research by AI agents by Baris Ari. -/

namespace H2WeightedNeighbourTranslations

open H2NeighbourTranslations

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The exact degree-product path count injects into the labelled incidence
set, with no minimum-degree assumption or pruning. -/
theorem weighted_translations (A B C : Finset G) (Γ F : Finset (G×G))
    (sums : ∀ p∈Γ,p.1+p.2∈C) :
    (∑ p∈F,
      (B.filter fun b => (p.1,b)∈Γ).card *
      (A.filter fun a => (a,p.2)∈Γ).card) ≤
      (incidences A B C F).card := by
  simpa only [shifts_card] using sum_shifts_le_incidences A B C Γ F sums

/-- Summing the weighted counts over a disjoint pencil partition needs no
injectivity between the different pencils' incidence sets. -/
theorem pencil_weight_sum {ι P : Type*} [DecidableEq P]
    (I : Finset ι) (pencil : ι → Finset P) (weight : P → ℕ) (M : ℕ)
    (disjoint : (I:Set ι).PairwiseDisjoint pencil)
    (bound : ∀ i∈I,(∑ p∈pencil i,weight p)≤M) :
    (∑ p∈I.biUnion pencil,weight p)≤I.card*M := by
  rw [Finset.sum_biUnion disjoint]
  calc
    _ ≤ ∑ _∈I,M := Finset.sum_le_sum bound
    _ = _ := by simp

end H2WeightedNeighbourTranslations

#print axioms H2WeightedNeighbourTranslations.weighted_translations
#print axioms H2WeightedNeighbourTranslations.pencil_weight_sum
