import MultiPathCorrelation
import ForestTransfer
import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

/-!
# Removing multi-path blocks from the local common-cycle overlap case

Use the verified cycle-separated transfer on the multi-path subgraph.
The remaining hypothesis keeps the local overlap assumptions and excludes
pairs lying in a cycle-separated union of paths with common endpoints.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace UniformForestBlocks

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

/-- A cycle-separated union of at least two paths containing both marked edges. -/
def HasMultiPathBlock {V : Type*} (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ (B : SimpleGraph V) (u v : V) (n : ℕ), B ≤ G ∧ CycleSeparated G B.edgeSet ∧
    e ∈ B.edgeSet ∧ f ∈ B.edgeSet ∧ 2 ≤ n ∧
    Nonempty (MultiPathForests.Presentation (Fin n) B u v)

/-- The strict inequality lifts from a cycle-separated multi-path subgraph. -/
theorem multiPathBlock_lt {V : Type*} [Finite V] {G : SimpleGraph V} {e f : Sym2 V}
    (h : HasMultiPathBlock G e f) (hne : e ≠ f) :
    numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f} := by
  obtain ⟨B, u, v, n, hB, hsep, he, hf, hn, ⟨P⟩⟩ := h
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact (strict_iff_subgraph hB hsep he hf).mpr (P.graph_lt he hf hne)

/-- The overlap problem restricted to marked pairs with no such block. -/
def NoMultiPathBlockOverlap : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → ¬ G.IsBridge e → ¬ G.IsBridge f →
    (∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    (∀ v (p : G.Walk v v), p.IsCycle → e ∈ p.edges → f ∈ p.edges →
      ¬ (∀ u (q : G.Walk u u), q.IsCycle → (∃ x ∈ p.edges, x ∈ q.edges) →
        ∀ x, x ∈ q.edges ↔ x ∈ p.edges)) →
    ¬ HasMultiPathBlock G e f →
    numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

/-- The remaining pairs suffice for the exact local overlap hypothesis. -/
theorem overlap_of_noMultiPathBlock (h : NoMultiPathBlockOverlap) :
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 := by
  classical
  intro V _ G e f he hf hne hbe hbf hcommon hoverlap
  by_cases hb : HasMultiPathBlock G e f
  · exact (multiPathBlock_lt hb hne).le
  · exact h V G e f he hf hne hbe hbf hcommon hoverlap hb

end UniformForestBlocks

#print axioms UniformForestBlocks.multiPathBlock_lt
#print axioms UniformForestBlocks.overlap_of_noMultiPathBlock
