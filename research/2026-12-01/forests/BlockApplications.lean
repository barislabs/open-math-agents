import ForestTransfer
import ThetaGraph
import IsolatedCycleForests

/-!
# Theta blocks and isolated cycle blocks

The complement contributes the same positive factor to each of the four
unmarked or marked counts, so the two previous strict inequalities lift.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace UniformForestBlocks

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

variable {V : Type*} [Finite V] {G B : SimpleGraph V} {e f : Sym2 V}

/-- A pair of distinct edges in a cycle-separated theta block has strict correlation inequality. -/
theorem theta_lt {u v : V} (P : ThetaForests.Presentation B u v) (hB : B ≤ G)
    (hsep : CycleSeparated G B.edgeSet) (he : e ∈ B.edgeSet) (hf : f ∈ B.edgeSet)
    (hne : e ≠ f) :
    numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f} :=
  (strict_iff_subgraph hB hsep he hf).mpr (P.graph_lt he hf hne)

/-- A graph consisting of one cycle and isolated vertices makes that cycle edge-isolated. -/
private lemma edgeIsolated_of_edgeSet_eq_cycle {v : V} {p : B.Walk v v}
    (hp : p.IsCycle) (hB : B.edgeSet = p.edgeSet) : IsolatedCycleForests.EdgeIsolated p := by
  classical
  let _ := Fintype.ofFinite V
  have hgraph : p.toSubgraph.spanningCoe = B :=
    edgeSet_injective (by rw [Subgraph.edgeSet_spanningCoe, p.edgeSet_toSubgraph, hB])
  have hcyc : B.IsCycles := hgraph ▸ hp.isCycles_spanningCoe_toSubgraph
  intro u q hq hcommon
  obtain ⟨⟨a, b⟩, ha, hqa⟩ := hcommon
  have closed {x y : V} (r : B.Walk x y) :
      x ∈ q.toSubgraph.verts → y ∈ q.toSubgraph.verts := by
    induction r with
    | nil => exact id
    | cons h _ ih =>
      intro hx
      exact ih (q.toSubgraph.edge_vert ((hq.adj_toSubgraph_iff_of_isCycles hcyc hx _).mpr h).symm)
  intro z
  refine ⟨fun hz => ?_, ?_⟩
  · change z ∈ p.edgeSet
    rw [← hB]
    exact q.edges_subset_edgeSet hz
  obtain ⟨x, y⟩ := z
  intro hxy
  have ha' := p.toSubgraph.edge_vert (p.adj_toSubgraph_iff_mem_edges.mpr ha)
  have hx' := p.toSubgraph.edge_vert (p.adj_toSubgraph_iff_mem_edges.mpr hxy)
  obtain ⟨r, _⟩ := (Subgraph.preconnected_iff_forall_exists_walk_subgraph _).mp
    p.toSubgraph_connected.preconnected ha' hx'
  have hx := closed r (q.toSubgraph.edge_vert (q.adj_toSubgraph_iff_mem_edges.mpr hqa))
  exact q.adj_toSubgraph_iff_mem_edges.mp
    ((hq.adj_toSubgraph_iff_of_isCycles hcyc hx y).mpr (p.edges_subset_edgeSet hxy))

/-- The strict correlation inequality lifts from a single cycle with cycle-separated attachments. -/
theorem cycle_lt {v : V} {p : B.Walk v v} (hp : p.IsCycle) (hBcycle : B.edgeSet = p.edgeSet)
    (hB : B ≤ G) (hsep : CycleSeparated G B.edgeSet)
    (he : e ∈ p.edges) (hf : f ∈ p.edges) (hne : e ≠ f) :
    numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f} := by
  let _ := Fintype.ofFinite V
  exact (strict_iff_subgraph hB hsep (p.edges_subset_edgeSet he) (p.edges_subset_edgeSet hf)).mpr
    (IsolatedCycleForests.count_lt hne hp he hf (edgeIsolated_of_edgeSet_eq_cycle hp hBcycle))

/-- Transfer directly from a host cycle whose edge set is cycle-separated. -/
theorem hostCycle_lt {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    (hsep : CycleSeparated G p.edgeSet) (he : e ∈ p.edges) (hf : f ∈ p.edges) (hne : e ≠ f) :
    numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f} := by
  let B := p.toSubgraph.spanningCoe
  have hB : B.edgeSet = p.edgeSet := p.toSubgraph.edgeSet_spanningCoe.trans p.edgeSet_toSubgraph
  have hmem (x) (hx : x ∈ p.edges) : x ∈ B.edgeSet := hB.symm ▸ hx
  have hcycle : B.edgeSet = (p.transfer B hmem).edgeSet :=
    hB.trans (p.edgeSet_transfer hmem).symm
  exact cycle_lt (hp.transfer hmem) hcycle p.toSubgraph.spanningCoe_le (hB.symm ▸ hsep)
    (by simpa using he) (by simpa using hf) hne

omit [Finite V] in
/-- The prior edge-isolation hypothesis puts every host cycle wholly on one side. -/
theorem cycleSeparated_of_edgeIsolated {v : V} {p : G.Walk v v}
    (hi : IsolatedCycleForests.EdgeIsolated p) : CycleSeparated G p.edgeSet := by
  classical
  intro u q hq
  by_cases h : ∃ x ∈ p.edges, x ∈ q.edges
  · exact Or.inl fun x hx => (hi u q hq h x).mp hx
  · exact Or.inr fun x hx hx' => h ⟨x, hx', hx⟩

end UniformForestBlocks

#print axioms UniformForestBlocks.theta_lt
#print axioms UniformForestBlocks.cycle_lt
#print axioms UniformForestBlocks.hostCycle_lt
#print axioms UniformForestBlocks.cycleSeparated_of_edgeIsolated
