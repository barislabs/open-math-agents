import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

/-!
# Strict negative correlation on an edge-isolated cycle

A forest chooses a proper subset of the cycle and, independently, a forest on the
remaining edges. The four counts on the cycle are the corresponding subset counts
with the full cycle removed in each case. Their product difference is positive.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace IsolatedCycleForests

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

/-- The edge set of a closed walk. -/
private def cycleEdges {V : Type*} {G : SimpleGraph V} {v : V} (p : G.Walk v v) : Set (Sym2 V) :=
  {e | e ∈ p.edges}

/-- Cycles that share an edge with this walk have the same edge set. -/
def EdgeIsolated {V : Type*} {G : SimpleGraph V} {v : V} (p : G.Walk v v) : Prop :=
  ∀ u (q : G.Walk u u), q.IsCycle → (∃ x ∈ p.edges, x ∈ q.edges) →
    ∀ x, x ∈ q.edges ↔ x ∈ p.edges

/-- Subsets of an edge set containing every specified edge. -/
private def choices {α : Type*} (C S : Set α) : Set (Set α) :=
  {T | T ⊆ C ∧ S ⊆ T}

/-- Proper subsets of an edge set containing every specified edge. -/
private def properChoices {α : Type*} (C S : Set α) : Set (Set α) :=
  choices C S \ {C}

/-- Restriction to the cycle and to its complement gives independent choices. -/
private def splitForests {V : Type*} {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) (hi : EdgeIsolated p) {S : Set (Sym2 V)} (hS : S ⊆ cycleEdges p) :
    {F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F} ≃
      properChoices (cycleEdges p) S ×
        {H : Set (Sym2 V) // H ⊆ G.edgeSet \ cycleEdges p ∧ (fromEdgeSet H).IsAcyclic} where
  toFun F := by
    refine ⟨⟨F.val ∩ cycleEdges p, ⟨Set.inter_subset_right, ?_⟩, ?_⟩,
      ⟨F.val \ cycleEdges p, fun _ hx => ⟨F.property.1 hx.1, hx.2⟩,
        F.property.2.1.anti (fromEdgeSet_mono Set.sdiff_subset)⟩⟩
    · exact fun _ hx => ⟨F.property.2.2 hx, hS hx⟩
    · intro h
      have hsub : cycleEdges p ⊆ F.val :=
        (Set.mem_singleton_iff.mp h).symm ▸ Set.inter_subset_left
      have hmem (x) (hx : x ∈ p.edges) : x ∈ (fromEdgeSet F.val).edgeSet := by
        rw [edgeSet_fromEdgeSet]
        exact ⟨hsub hx, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet hx)⟩
      exact F.property.2.1 (p.transfer _ hmem) (hp.transfer hmem)
  invFun pair := by
    classical
    obtain ⟨⟨T, ⟨hTC, hST⟩, hproper⟩, ⟨H, hHG, hH⟩⟩ := pair
    have hsub : T ∪ H ⊆ G.edgeSet :=
      Set.union_subset (hTC.trans p.edges_subset_edgeSet) (hHG.trans Set.sdiff_subset)
    refine ⟨T ∪ H, hsub, ?_, hST.trans Set.subset_union_left⟩
    intro u q hq
    have hmem (x) (hx : x ∈ q.edges) : x ∈ T ∪ H := by
      have hm := q.edges_subset_edgeSet hx
      rw [edgeSet_fromEdgeSet] at hm
      exact hm.1
    let r := q.transfer G (fun x hx => hsub (hmem x hx))
    have hr : r.IsCycle := hq.transfer _
    have hedges : r.edges = q.edges := q.edges_transfer _
    by_cases h : ∃ x ∈ p.edges, x ∈ r.edges
    · have hC := hi u r hr h
      apply hproper
      apply Set.mem_singleton_iff.mpr (Set.Subset.antisymm hTC ?_)
      intro x hx
      exact (hmem x (hedges ▸ (hC x).2 hx)).resolve_right (fun hh => (hHG hh).2 hx)
    · have hqH (x) (hx : x ∈ q.edges) : x ∈ (fromEdgeSet H).edgeSet := by
        rw [edgeSet_fromEdgeSet]
        exact ⟨(hmem x hx).resolve_left (fun hT => h ⟨x, hTC hT, hedges.symm ▸ hx⟩),
          G.not_isDiag_of_mem_edgeSet (hsub (hmem x hx))⟩
      exact hH (q.transfer _ hqH) (hq.transfer hqH)
  left_inv F := by
    classical
    apply Subtype.ext
    exact Set.inter_union_sdiff _ _
  right_inv pair := by
    classical
    obtain ⟨⟨T, ⟨hTC, _⟩, _⟩, ⟨H, hHG, _⟩⟩ := pair
    have hdisj : Disjoint H (cycleEdges p) :=
      Set.disjoint_left.mpr (fun _ hx => (hHG hx).2)
    apply Prod.ext <;> apply Subtype.ext
    · change (T ∪ H) ∩ cycleEdges p = T
      rw [Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left hTC,
        Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.union_empty]
    · change (T ∪ H) \ cycleEdges p = H
      rw [Set.union_sdiff_distrib, Set.sdiff_eq_empty.mpr hTC,
        sdiff_eq_left.mpr hdisj, Set.empty_union]

/-- Count proper subsets by choosing free edges and removing the full set. -/
private lemma countProper {α : Type*} [Finite α] {C S : Set α} (hS : S ⊆ C) :
    (properChoices C S).ncard = 2 ^ (C.ncard - S.ncard) - 1 := by
  classical
  rw [properChoices, Set.ncard_sdiff_singleton_of_mem (show C ∈ choices C S from ⟨le_rfl, hS⟩)]
  suffices (choices C S).ncard = (𝒫 (C \ S)).ncard by
    rw [this, Set.ncard_powerset, Set.ncard_sdiff' hS]
  apply Set.ncard_congr (fun T _ => T \ S)
  · exact fun T hT => Set.sdiff_subset_sdiff_left hT.1
  · intro T U hT hU h
    have hTU := congrArg (fun A : Set α => A ∪ S) h
    simpa only [Set.sdiff_union_of_subset hT.2, Set.sdiff_union_of_subset hU.2] using hTU
  · intro T hT
    refine ⟨T ∪ S, ⟨Set.union_subset (hT.trans Set.sdiff_subset) hS, Set.subset_union_right⟩, ?_⟩
    ext x
    have hn : x ∈ T → x ∉ S := fun hx => (hT hx).2
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto

/-- Distinct edges on an edge-isolated cycle are strictly negatively correlated. -/
theorem count_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {e f : Sym2 V}
    (hne : e ≠ f) {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    (he : e ∈ p.edges) (hf : f ∈ p.edges) (hi : EdgeIsolated p) :
    numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f} := by
  classical
  let C := cycleEdges p
  let R : Set (Set (Sym2 V)) :=
    {H | H ⊆ G.edgeSet \ C ∧ (fromEdgeSet H).IsAcyclic}
  have hR : 0 < R.ncard := (Set.ncard_pos (s := R)).mpr
    ⟨∅, Set.empty_subset _, by simp [fromEdgeSet_empty]⟩
  have factor (S : Set (Sym2 V)) (hS : S ⊆ C) :
      numForests G S = (2 ^ (C.ncard - S.ncard) - 1) * R.ncard := by
    change Nat.card {F : Set (Sym2 V) // F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F} = _
    rw [Nat.card_congr (splitForests hp hi hS), Nat.card_prod]
    change (properChoices C S).ncard * R.ncard = _
    rw [countProper hS]
  have hpC : ({e, f} : Set (Sym2 V)) ⊆ C :=
    Set.insert_subset (show e ∈ C from he) (Set.singleton_subset_iff.mpr hf)
  have hsize : 2 ≤ C.ncard := Set.ncard_pair hne ▸ Set.ncard_le_ncard hpC
  let k : ℕ := 2 ^ (C.ncard - 2)
  have hpow1 : 2 ^ (C.ncard - 1) = k * 2 := by
    rw [show C.ncard - 1 = (C.ncard - 2) + 1 by omega, pow_succ]
  have hpow2 : 2 ^ C.ncard = k * 4 := by
    nth_rw 1 [show C.ncard = (C.ncard - 2) + 2 by omega]
    rw [pow_add]
    rfl
  have base (k : ℕ) (hk : 0 < k) : (k - 1) * (k * 4 - 1) < (k * 2 - 1) ^ 2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show (1 + j) - 1 = j by omega, show (1 + j) * 4 - 1 = 4 * j + 3 by omega,
      show (1 + j) * 2 - 1 = 2 * j + 1 by omega]
    nlinarith
  have hbase := base k (by dsimp [k]; positivity)
  rw [factor _ hpC, factor _ (Set.empty_subset _), factor _ (Set.singleton_subset_iff.mpr he),
    factor _ (Set.singleton_subset_iff.mpr hf), Set.ncard_pair hne, Set.ncard_empty, Nat.sub_zero,
    Set.ncard_singleton, Set.ncard_singleton, hpow1, hpow2]
  change ((k - 1) * R.ncard) * ((k * 4 - 1) * R.ncard) < _
  calc
    _ = (k - 1) * (k * 4 - 1) * (R.ncard * R.ncard) := by ring
    _ < (k * 2 - 1) ^ 2 * (R.ncard * R.ncard) :=
      Nat.mul_lt_mul_of_pos_right hbase (Nat.mul_pos hR hR)
    _ = _ := by ring

end IsolatedCycleForests


#print axioms IsolatedCycleForests.count_lt
