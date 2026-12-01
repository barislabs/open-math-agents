import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

/-!
# Forest counts across an edge partition

Restricting a forest to the two parts of a partition gives independent choices
when every simple cycle lies wholly in one part. The inverse is union: a cycle
in the union would already be a cycle in one of the two forests. This adapts the
bijection from the separate-cycle proof to the exact OMA forest counts.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace UniformForestBlocks

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

variable {V : Type*}

/-- Each simple cycle uses edges from only one side of the partition. -/
def CycleSeparated (G : SimpleGraph V) (A : Set (Sym2 V)) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle →
    (∀ e ∈ p.edges, e ∈ A) ∨ (∀ e ∈ p.edges, e ∉ A)

/-- Forest edge sets in a region with all prescribed edges present. -/
private abbrev Forests (A S : Set (Sym2 V)) :=
  {F : Set (Sym2 V) // F ⊆ A ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}

/-- Restriction and union give inverse maps between marked forests and pairs of forests. -/
private def splitForests (G : SimpleGraph V) (A S : Set (Sym2 V))
    (hsep : CycleSeparated G A) :
    Forests G.edgeSet S ≃ Forests (G.edgeSet ∩ A) (S ∩ A) ×
      Forests (G.edgeSet \ A) (S \ A) where
  toFun F :=
    (⟨F.val ∩ A, fun _ h => ⟨F.property.1 h.1, h.2⟩,
      F.property.2.1.anti (fromEdgeSet_mono Set.inter_subset_left),
      fun _ h => ⟨F.property.2.2 h.1, h.2⟩⟩,
     ⟨F.val \ A, fun _ h => ⟨F.property.1 h.1, h.2⟩,
      F.property.2.1.anti (fromEdgeSet_mono Set.sdiff_subset),
      fun _ h => ⟨F.property.2.2 h.1, h.2⟩⟩)
  invFun pair := by
    classical
    obtain ⟨⟨F, hFA, hF, hFS⟩, ⟨H, hHA, hH, hHS⟩⟩ := pair
    have hsub : F ∪ H ⊆ G.edgeSet :=
      Set.union_subset (hFA.trans Set.inter_subset_left) (hHA.trans Set.sdiff_subset)
    refine ⟨F ∪ H, hsub, ?_, ?_⟩
    · intro v p hp
      have hedge (e) (he : e ∈ p.edges) : e ∈ (F ∪ H) \ Sym2.diagSet :=
        edgeSet_fromEdgeSet _ ▸ p.edges_subset_edgeSet he
      have hG (e) (he : e ∈ p.edges) : e ∈ G.edgeSet := hsub (hedge e he).1
      rcases hsep v (p.transfer G hG) (hp.transfer hG) with left | right
      · have hpf (e) (he : e ∈ p.edges) : e ∈ (fromEdgeSet F).edgeSet := by
          have heA : e ∈ A := left e (by simpa using he)
          rw [edgeSet_fromEdgeSet]
          exact ⟨(hedge e he).1.resolve_right fun h => (hHA h).2 heA, (hedge e he).2⟩
        exact hF (p.transfer _ hpf) (hp.transfer hpf)
      · have hph (e) (he : e ∈ p.edges) : e ∈ (fromEdgeSet H).edgeSet := by
          have heA : e ∉ A := right e (by simpa using he)
          rw [edgeSet_fromEdgeSet]
          exact ⟨(hedge e he).1.resolve_left fun h => heA (hFA h).2, (hedge e he).2⟩
        exact hH (p.transfer _ hph) (hp.transfer hph)
    · intro e he
      by_cases h : e ∈ A
      · exact Or.inl (hFS ⟨he, h⟩)
      · exact Or.inr (hHS ⟨he, h⟩)
  left_inv F := Subtype.ext (Set.inter_union_sdiff _ _)
  right_inv pair := by
    obtain ⟨⟨F, hFA, _, _⟩, ⟨H, hHA, _, _⟩⟩ := pair
    have hF : F ⊆ A := hFA.trans Set.inter_subset_right
    have hH : Disjoint H A := Set.disjoint_left.mpr fun _ hx => (hHA hx).2
    apply Prod.ext <;> apply Subtype.ext
    · change (F ∪ H) ∩ A = F
      rw [Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left hF,
        Set.disjoint_iff_inter_eq_empty.mp hH, Set.union_empty]
    · change (F ∪ H) \ A = H
      rw [Set.union_sdiff_distrib, Set.sdiff_eq_empty.mpr hF,
        sdiff_eq_left.mpr hH, Set.empty_union]

/-- A set of existing edges is unchanged by taking the edge set of its graph. -/
private lemma edgeSet_restrict {G : SimpleGraph V} {A : Set (Sym2 V)}
    (hA : A ⊆ G.edgeSet) : (fromEdgeSet A).edgeSet = A :=
  (edgeSet_fromEdgeSet _).trans (sdiff_eq_left.mpr <|
    Set.disjoint_left.mpr fun _ he => G.not_isDiag_of_mem_edgeSet (hA he))

/-- The exact OMA forest count factors, for any set of prescribed edges. -/
theorem numForests_partition (G : SimpleGraph V) (A S : Set (Sym2 V))
    (hsep : CycleSeparated G A) :
    numForests G S =
      numForests (fromEdgeSet (G.edgeSet ∩ A)) (S ∩ A) *
        numForests (fromEdgeSet (G.edgeSet \ A)) (S \ A) := by
  unfold numForests
  rw [edgeSet_restrict (G := G) Set.inter_subset_left,
    edgeSet_restrict (G := G) Set.sdiff_subset]
  exact (Nat.card_congr (splitForests G A S hsep)).trans (Nat.card_prod _ _)

/-- Restricting to all parts and taking their union are inverse operations. -/
private def splitForestsFamily {ι : Type*} (G : SimpleGraph V) (B : ι → SimpleGraph V)
    (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet) (hcover : (⋃ i, (B i).edgeSet) = G.edgeSet)
    (hdisj : Pairwise fun i j => Disjoint (B i).edgeSet (B j).edgeSet)
    (hsep : ∀ v (p : G.Walk v v), p.IsCycle → ∃ i, ∀ e ∈ p.edges, e ∈ (B i).edgeSet) :
    Forests G.edgeSet S ≃ ∀ i, Forests (B i).edgeSet (S ∩ (B i).edgeSet) where
  toFun F i :=
    ⟨F.val ∩ (B i).edgeSet, Set.inter_subset_right,
      F.property.2.1.anti (fromEdgeSet_mono Set.inter_subset_left),
      fun _ h => ⟨F.property.2.2 h.1, h.2⟩⟩
  invFun parts := by
    let F := ⋃ i, (parts i).val
    have hFG : F ⊆ G.edgeSet := by
      rw [← hcover]
      exact Set.iUnion_mono fun i => (parts i).property.1
    refine ⟨F, hFG, ?_, ?_⟩
    · intro v p hp
      have hedge (e) (he : e ∈ p.edges) : e ∈ F \ Sym2.diagSet :=
        edgeSet_fromEdgeSet _ ▸ p.edges_subset_edgeSet he
      have hG (e) (he : e ∈ p.edges) : e ∈ G.edgeSet := hFG (hedge e he).1
      obtain ⟨i, hi⟩ := hsep v (p.transfer G hG) (hp.transfer hG)
      have ht (e) (he : e ∈ p.edges) : e ∈ (fromEdgeSet (parts i).val).edgeSet := by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hedge e he).1
        have heB : e ∈ (B i).edgeSet := hi e (by simpa using he)
        have hij : i = j := by
          by_contra h
          exact Set.disjoint_left.mp (hdisj h) heB ((parts j).property.1 hj)
        subst j
        rw [edgeSet_fromEdgeSet]
        exact ⟨hj, (hedge e he).2⟩
      exact (parts i).property.2.1 (p.transfer _ ht) (hp.transfer ht)
    · intro e he
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ hS he)
      exact Set.mem_iUnion.mpr ⟨i, (parts i).property.2.2 ⟨he, hi⟩⟩
  left_inv F := by
    apply Subtype.ext
    change (⋃ i, F.val ∩ (B i).edgeSet) = F.val
    rw [← Set.inter_iUnion, hcover, Set.inter_eq_self_of_subset_left F.property.1]
  right_inv parts := by
    funext i
    apply Subtype.ext
    change (⋃ j, (parts j).val) ∩ (B i).edgeSet = (parts i).val
    ext e
    constructor
    · rintro ⟨he, hi⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
      have hij : i = j := by
        by_contra h
        exact Set.disjoint_left.mp (hdisj h) hi ((parts j).property.1 hj)
      exact hij.symm ▸ hj
    · exact fun he => ⟨Set.mem_iUnion.mpr ⟨i, he⟩, (parts i).property.1 he⟩

/-- For a finite edge partition, multiply the counts with the marks restricted to each part. -/
theorem numForests_partition_family {ι : Type*} [Fintype ι] (G : SimpleGraph V)
    (B : ι → SimpleGraph V) (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet)
    (hcover : (⋃ i, (B i).edgeSet) = G.edgeSet)
    (hdisj : Pairwise fun i j => Disjoint (B i).edgeSet (B j).edgeSet)
    (hsep : ∀ v (p : G.Walk v v), p.IsCycle → ∃ i, ∀ e ∈ p.edges, e ∈ (B i).edgeSet) :
    numForests G S = ∏ i, numForests (B i) (S ∩ (B i).edgeSet) := by
  exact (Nat.card_congr (splitForestsFamily G B S hS hcover hdisj hsep)).trans Nat.card_pi

/-- The subgraph and the graph on the remaining edges give the two factors. -/
theorem numForests_subgraph {G B : SimpleGraph V} (hB : B ≤ G)
    (hsep : CycleSeparated G B.edgeSet) (S : Set (Sym2 V)) :
    numForests G S =
      numForests B (S ∩ B.edgeSet) * numForests (G \ B) (S \ B.edgeSet) := by
  simpa only [Set.inter_eq_self_of_subset_right (edgeSet_mono hB), fromEdgeSet_edgeSet,
    ← edgeSet_sdiff] using numForests_partition G B.edgeSet S hsep

/-- There is at least one unmarked forest in a finite graph. -/
private lemma numForests_empty_pos [Finite V] (G : SimpleGraph V) :
    0 < numForests G ∅ := by
  unfold numForests
  exact (Set.ncard_pos (s := _)).mpr ⟨∅, Set.empty_subset _, by simp⟩

/-- The product inequality in the host is strict exactly when it is strict in the block. -/
theorem strict_iff_subgraph [Finite V] {G B : SimpleGraph V} (hB : B ≤ G)
    (hsep : CycleSeparated G B.edgeSet) {e f : Sym2 V}
    (he : e ∈ B.edgeSet) (hf : f ∈ B.edgeSet) :
    (numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f}) ↔
      (numForests B {e, f} * numForests B ∅ < numForests B {e} * numForests B {f}) := by
  have factor (S : Set (Sym2 V)) (hS : S ⊆ B.edgeSet) :
      numForests G S = numForests B S * numForests (G \ B) ∅ := by
    rw [numForests_subgraph hB hsep, Set.inter_eq_self_of_subset_left hS,
      Set.sdiff_eq_empty.mpr hS]
  rw [factor _ (Set.insert_subset he (Set.singleton_subset_iff.mpr hf)),
    factor _ (Set.empty_subset _), factor _ (Set.singleton_subset_iff.mpr he),
    factor _ (Set.singleton_subset_iff.mpr hf)]
  let c := numForests (G \ B) ∅
  have regroup (x y : ℕ) : (x * c) * (y * c) = (x * y) * (c * c) := by ac_rfl
  rw [regroup, regroup, Nat.mul_lt_mul_right (Nat.mul_pos
    (numForests_empty_pos (G \ B)) (numForests_empty_pos (G \ B)))]

/-- If only one vertex can be incident to edges from both sides, cycles stay on one side. -/
theorem cycleSeparated_of_cutVertex {G : SimpleGraph V} {A : Set (Sym2 V)} (c : V)
    (hcut : ∀ ⦃w x y⦄, G.Adj w x → G.Adj w y → w ≠ c →
      (s(w, x) ∈ A ↔ s(w, y) ∈ A)) :
    CycleSeparated G A := by
  classical
  have sameSide (v : V) (p : G.Walk v v)
      (hint : ∀ i, 0 < i → i < p.length → p.getVert i ≠ c) :
      (∀ e ∈ p.edges, e ∈ A) ∨ (∀ e ∈ p.edges, e ∉ A) := by
    let edgeAt (i : ℕ) := s(p.getVert i, p.getVert (i + 1))
    have side (i : ℕ) (hi : i < p.length) : edgeAt i ∈ A ↔ edgeAt 0 ∈ A := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hi' : i < p.length := by omega
        have h := hcut (p.adj_getVert_succ hi').symm (p.adj_getVert_succ hi)
          (hint (i + 1) (by omega) hi)
        rw [Sym2.eq_swap (a := p.getVert (i + 1)) (b := p.getVert i)] at h
        exact h.symm.trans (ih hi')
    have every (e : Sym2 V) (he : e ∈ p.edges) : e ∈ A ↔ edgeAt 0 ∈ A := by
      obtain ⟨i, hlen, rfl⟩ := List.mem_iff_getElem.mp he
      rw [Walk.getElem_edges hlen]
      exact side i (p.length_edges ▸ hlen)
    by_cases h : edgeAt 0 ∈ A
    · exact Or.inl fun e he => (every e he).mpr h
    · exact Or.inr fun e he hA => h ((every e he).mp hA)
  intro v p hp
  by_cases hc : c ∈ p.support
  · let q := p.rotate c hc
    have hq : q.IsCycle := hp.rotate hc
    have hint (i : ℕ) (hi : 0 < i) (hil : i < q.length) : q.getVert i ≠ c :=
      fun h => ((hq.getVert_endpoint_iff (by omega)).mp h).elim (by omega) (by omega)
    simpa only [q, (p.rotate_edges c hc).perm.mem_iff] using sameSide c q hint
  · exact sameSide v p fun i _ _ h => hc (h ▸ p.getVert_mem_support i)

/-- Two graphs glued along at most the single vertex c give a cycle-separated partition. -/
theorem cycleSeparated_sup_of_cutVertex {B H : SimpleGraph V} (c : V)
    (hcut : ∀ ⦃w x y⦄, B.Adj w x → H.Adj w y → w = c) :
    CycleSeparated (B ⊔ H) B.edgeSet := by
  apply cycleSeparated_of_cutVertex c
  intro w x y hx hy hw
  rw [mem_edgeSet, mem_edgeSet]
  exact ⟨fun h => hy.resolve_right (fun h' => hw (hcut h h')),
    fun h => hx.resolve_right (fun h' => hw (hcut h h'))⟩

/-- A block stays cycle-separated when each attachment meets its own remainder at one vertex. -/
theorem cycleSeparated_of_attachments {ι : Type*} {G B : SimpleGraph V}
    (H : ι → SimpleGraph V) (c : ι → V)
    (hcover : ∀ e ∈ G.edgeSet, e ∉ B.edgeSet → ∃ i, e ∈ (H i).edgeSet)
    (hdisj : ∀ i, Disjoint (H i).edgeSet B.edgeSet)
    (hcut : ∀ i ⦃w x y⦄, (H i).Adj w x → (G \ H i).Adj w y → w = c i) :
    CycleSeparated G B.edgeSet := by
  classical
  have hstay (i : ι) : CycleSeparated G (H i).edgeSet := by
    apply cycleSeparated_of_cutVertex (c i)
    intro w x y hx hy hw
    rw [mem_edgeSet, mem_edgeSet]
    exact ⟨fun hxH => by_contra fun hyH => hw (hcut i hxH ⟨hy, hyH⟩),
      fun hyH => by_contra fun hxH => hw (hcut i hyH ⟨hx, hxH⟩)⟩
  intro v p hp
  by_cases h : ∃ e ∈ p.edges, e ∈ B.edgeSet
  · obtain ⟨e, hep, heB⟩ := h
    left
    intro x hxp
    by_contra hxB
    obtain ⟨i, hxH⟩ := hcover x (p.edges_subset_edgeSet hxp) hxB
    rcases hstay i v p hp with hall | hnone
    · exact Set.disjoint_left.mp (hdisj i) (hall e hep) heB
    · exact hnone x hxp hxH
  · exact Or.inr fun e he heB => h ⟨e, he, heB⟩

end UniformForestBlocks

#print axioms UniformForestBlocks.numForests_partition
#print axioms UniformForestBlocks.numForests_partition_family
#print axioms UniformForestBlocks.strict_iff_subgraph
#print axioms UniformForestBlocks.cycleSeparated_sup_of_cutVertex

#print axioms UniformForestBlocks.cycleSeparated_of_attachments
