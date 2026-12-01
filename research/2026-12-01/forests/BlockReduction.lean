import BlockApplications

/-!
# Removing theta blocks from the common-cycle overlap case

If a cycle-separated theta block contains the marked pair, the strict
inequality solves that instance. The remaining hypothesis keeps the overlap
statement and excludes only those pairs for which such a block exists.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace UniformForestBlocks

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

/-- A cycle-separated theta subgraph containing both specified edges. -/
def HasThetaBlock {V : Type*} (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ (B : SimpleGraph V) (u v : V), B ≤ G ∧ CycleSeparated G B.edgeSet ∧
    e ∈ B.edgeSet ∧ f ∈ B.edgeSet ∧ Nonempty (ThetaForests.Presentation B u v)

/-- The common-cycle overlap problem for pairs with no cycle-separated theta block. -/
def NoThetaBlockOverlap : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → ¬ G.IsBridge e → ¬ G.IsBridge f →
    (∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    (∀ v (p : G.Walk v v), p.IsCycle → e ∈ p.edges → f ∈ p.edges →
      ¬ (∀ u (q : G.Walk u u), q.IsCycle → (∃ x ∈ p.edges, x ∈ q.edges) →
        ∀ x, x ∈ q.edges ↔ x ∈ p.edges)) →
    ¬ HasThetaBlock G e f →
    numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

/-- The remaining cases suffice for the exact local overlap hypothesis. -/
theorem overlap_of_noThetaBlock (h : NoThetaBlockOverlap) :
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 := by
  classical
  intro V _ G e f he hf hne hbe hbf hcommon hoverlap
  by_cases ht : HasThetaBlock G e f
  · obtain ⟨B, u, v, hB, hsep, heB, hfB, ⟨P⟩⟩ := ht
    exact (theta_lt P hB hsep heB hfB hne).le
  · exact h V G e f he hf hne hbe hbf hcommon hoverlap ht

end UniformForestBlocks

#print axioms UniformForestBlocks.overlap_of_noThetaBlock
