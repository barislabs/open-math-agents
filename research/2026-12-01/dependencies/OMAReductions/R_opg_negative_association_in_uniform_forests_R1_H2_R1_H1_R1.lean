import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1

/-!
# Isolated and overlapping common cycles

A cycle is edge-isolated if every cycle meeting it in an edge has the same edge set.
Split according to whether the marked pair belongs to an edge-isolated cycle.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

/-- The marked edges belong to a common edge-isolated cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ≠ f → (∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges ∧
      (∀ u (q : G.Walk u u), q.IsCycle → (∃ x ∈ p.edges, x ∈ q.edges) →
        ∀ x, x ∈ q.edges ↔ x ∈ p.edges)) →
    numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

/-- The marked edges share a cycle, and each such cycle overlaps a distinct cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → ¬ G.IsBridge e → ¬ G.IsBridge f →
    (∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    (∀ v (p : G.Walk v v), p.IsCycle → e ∈ p.edges → f ∈ p.edges →
      ¬ (∀ u (q : G.Walk u u), q.IsCycle → (∃ x ∈ p.edges, x ∈ q.edges) →
        ∀ x, x ∈ q.edges ↔ x ∈ p.edges)) →
    numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

theorem main : H1 → H2 → OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1.H1 := by
  intro isolated overlap V _ G e f he hf hne hbe hbf hcommon
  by_cases h : ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges ∧
      (∀ u (q : G.Walk u u), q.IsCycle → (∃ x ∈ p.edges, x ∈ q.edges) →
        ∀ x, x ∈ q.edges ↔ x ∈ p.edges)
  · exact isolated V G e f hne h
  · exact overlap V G e f he hf hne hbe hbf hcommon
      (fun v p hp hep hfp hi => h ⟨v, p, hp, hep, hfp, hi⟩)

end OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

#print axioms OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.main

