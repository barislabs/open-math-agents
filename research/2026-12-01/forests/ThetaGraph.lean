import ThetaForests
import ThetaWalks
import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

/-!
# Strict negative correlation for theta graphs

Forests containing a given set of edges are in bijection with the admissible
triples of omitted free edges. This transfers the count and the two strict
product inequalities to the exact forest count used by the OMA statement.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace ThetaForests.Presentation

open SimpleGraph Set OMA.S_opg_negative_association_in_uniform_forests

variable {V : Type*} {G : SimpleGraph V} {u v : V} (P : Presentation G u v)

/-- The union of the three path edge sets is the full graph edge set. -/
lemma edgeSet_eq : G.edgeSet = P.edges 0 ∪ P.edges 1 ∪ P.edges 2 := by
  ext e
  simp only [Set.mem_union]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := P.cover h
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact (P.path 0).edges_subset_edgeSet h
    · exact (P.path 1).edges_subset_edgeSet h
    · exact (P.path 2).edges_subset_edgeSet h

/-- In the three-path ordering, acyclicity is equivalent to two incomplete paths. -/
private lemma acyclic_iff_omissions {F : Set (Sym2 V)} (hF : F ⊆ G.edgeSet) :
    (fromEdgeSet F).IsAcyclic ↔
      ((P.edges 0 \ F).Nonempty ∧ (P.edges 1 \ F).Nonempty) ∨
      ((P.edges 0 \ F).Nonempty ∧ (P.edges 2 \ F).Nonempty) ∨
      ((P.edges 1 \ F).Nonempty ∧ (P.edges 2 \ F).Nonempty) := by
  classical
  simp only [Set.nonempty_iff_ne_empty, ne_eq, Set.sdiff_eq_empty]
  rw [P.acyclic_iff hF]
  constructor
  · intro h
    have h01 := h (i := 0) (j := 1) (by decide)
    have h02 := h (i := 0) (j := 2) (by decide)
    have h12 := h (i := 1) (j := 2) (by decide)
    tauto
  · intro h i j hij hi hj
    fin_cases i <;> fin_cases j
    all_goals first | exact hij rfl | tauto

/-- Exact uniform-forest count with any set of forced present edges. -/
theorem numForests_eq_count [Finite V] {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    numForests G S = count (P.edges 0 \ S) (P.edges 1 \ S) (P.edges 2 \ S) := by
  classical
  let A := P.edges 0
  let B := P.edges 1
  let C := P.edges 2
  change {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}.ncard = _
  unfold count
  have hab := Set.disjoint_left.mp (P.disjoint_edges (i := 0) (j := 1) (by decide))
  have hac := Set.disjoint_left.mp (P.disjoint_edges (i := 0) (j := 2) (by decide))
  have hbc := Set.disjoint_left.mp (P.disjoint_edges (i := 1) (j := 2) (by decide))
  apply Set.ncard_congr (fun F _ => (A \ F, B \ F, C \ F))
  · intro F hF
    have restr (X : Set (Sym2 V)) : X \ F ⊆ X \ S :=
      fun _ h => ⟨h.1, fun hs => h.2 (hF.2.2 hs)⟩
    exact ⟨restr _, restr _, restr _, (P.acyclic_iff_omissions hF.1).mp hF.2.1⟩
  · intro F H hF hH h
    have hunion (X : Set (Sym2 V)) :
        (A \ X) ∪ (B \ X) ∪ (C \ X) = G.edgeSet \ X := by
      rw [P.edgeSet_eq]
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, A, B, C]
      tauto
    have heq := congrArg (fun T : Set (Sym2 V) × Set (Sym2 V) × Set (Sym2 V) =>
      T.1 ∪ T.2.1 ∪ T.2.2) h
    change (A \ F) ∪ (B \ F) ∪ (C \ F) = (A \ H) ∪ (B \ H) ∪ (C \ H) at heq
    rw [hunion F, hunion H] at heq
    have hh := congrArg (fun T : Set (Sym2 V) => G.edgeSet \ T) heq
    simpa only [Set.sdiff_sdiff_cancel_left hF.1, Set.sdiff_sdiff_cancel_left hH.1] using hh
  · intro T hT
    obtain ⟨hA, hB, hC, hIncomplete⟩ := hT
    let F := G.edgeSet \ (T.1 ∪ T.2.1 ∪ T.2.2)
    have hFG : F ⊆ G.edgeSet := Set.sdiff_subset
    have hSF : S ⊆ F := by
      intro e he
      refine ⟨hS he, ?_⟩
      rintro ((h | h) | h)
      · exact (hA h).2 he
      · exact (hB h).2 he
      · exact (hC h).2 he
    have h₀ : A \ F = T.1 := by
      ext e
      have hAG (h : e ∈ A) : e ∈ G.edgeSet := (P.path 0).edges_subset_edgeSet h
      have ha (h : e ∈ T.1) : e ∈ A := (hA h).1
      have hb (h : e ∈ A) (ht : e ∈ T.2.1) : False := hab h (hB ht).1
      have hc (h : e ∈ A) (ht : e ∈ T.2.2) : False := hac h (hC ht).1
      simp only [F, Set.mem_sdiff, Set.mem_union]
      tauto
    have h₁ : B \ F = T.2.1 := by
      ext e
      have hBG (h : e ∈ B) : e ∈ G.edgeSet := (P.path 1).edges_subset_edgeSet h
      have ha (h : e ∈ B) (ht : e ∈ T.1) : False := hab (hA ht).1 h
      have hb (h : e ∈ T.2.1) : e ∈ B := (hB h).1
      have hc (h : e ∈ B) (ht : e ∈ T.2.2) : False := hbc h (hC ht).1
      simp only [F, Set.mem_sdiff, Set.mem_union]
      tauto
    have h₂ : C \ F = T.2.2 := by
      ext e
      have hCG (h : e ∈ C) : e ∈ G.edgeSet := (P.path 2).edges_subset_edgeSet h
      have ha (h : e ∈ C) (ht : e ∈ T.1) : False := hac (hA ht).1 h
      have hb (h : e ∈ C) (ht : e ∈ T.2.1) : False := hbc (hB ht).1 h
      have hc (h : e ∈ T.2.2) : e ∈ C := (hC h).1
      simp only [F, Set.mem_sdiff, Set.mem_union]
      tauto
    have hForest := (P.acyclic_iff_omissions hFG).mpr (by
      change ((A \ F).Nonempty ∧ (B \ F).Nonempty) ∨
        ((A \ F).Nonempty ∧ (C \ F).Nonempty) ∨ ((B \ F).Nonempty ∧ (C \ F).Nonempty)
      rwa [h₀, h₁, h₂])
    exact ⟨F, ⟨hFG, hForest, hSF⟩, Prod.ext h₀ (Prod.ext h₁ h₂)⟩

/-- Closed count formula, with one power of two per path's free edge set. -/
theorem numForests_eq_int [Finite V] {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    let x : ℤ := 2 ^ (P.edges 0 \ S).ncard
    let y : ℤ := 2 ^ (P.edges 1 \ S).ncard
    let z : ℤ := 2 ^ (P.edges 2 \ S).ncard
    (numForests G S : ℤ) = x * y * z - x - y - z + 2 := by
  dsimp only
  rw [P.numForests_eq_count hS, count_eq_int]

/-- Permuting the paths preserves a presentation of the same graph. -/
def reindex (σ : Equiv.Perm (Fin 3)) : Presentation G u v where
  ends_ne := P.ends_ne
  path i := P.path (σ i)
  isPath i := P.isPath (σ i)
  distinct := P.distinct.comp σ.injective
  internallyDisjoint := by
    intro i j h
    exact P.internallyDisjoint (σ.injective.ne h)
  cover := by
    intro e he
    obtain ⟨i, hi⟩ := P.cover he
    exact ⟨σ.symm i, by simpa using hi⟩

/-- All members of each path edge set are edges of the graph. -/
lemma edges_subset (i : Fin 3) : P.edges i ⊆ G.edgeSet :=
  (P.path i).edges_subset_edgeSet

/-- Each path has a nonempty edge set. -/
lemma edges_nonempty (i : Fin 3) : (P.edges i).Nonempty :=
  let ⟨e, he, _⟩ := P.first_edge i
  ⟨e, he⟩

/-- An edge of one path cannot also belong to a different path. -/
private lemma not_mem_other {i j : Fin 3} (hne : i ≠ j) {e : Sym2 V} (he : e ∈ P.edges j) :
    e ∉ P.edges i := fun h => Set.disjoint_left.mp (P.disjoint_edges hne) h he

/-- Marks on the first two paths give the cross-path strict product inequality. -/
theorem graph_lt_different [Finite V] {e f : Sym2 V}
    (he : e ∈ P.edges 0) (hf : f ∈ P.edges 1) :
    numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f} := by
  have hE := Set.singleton_subset_iff.mpr (P.edges_subset 0 he)
  have hF := Set.singleton_subset_iff.mpr (P.edges_subset 1 hf)
  have hEF := Set.insert_subset (P.edges_subset 0 he) hF
  rw [P.numForests_eq_count hEF, P.numForests_eq_count (Set.empty_subset _),
    P.numForests_eq_count hE, P.numForests_eq_count hF]
  have h₀ := P.not_mem_other (i := 0) (j := 1) (by decide) hf
  have h₁ := P.not_mem_other (i := 1) (j := 0) (by decide) he
  have h₂e := P.not_mem_other (i := 2) (j := 0) (by decide) he
  have h₂f := P.not_mem_other (i := 2) (j := 1) (by decide) hf
  have hpair : P.edges 0 \ {e, f} = P.edges 0 \ {e} := by
    rw [Set.pair_comm, Set.sdiff_insert_of_notMem h₀]
  simpa [hpair, Set.sdiff_insert_of_notMem h₁, Set.sdiff_insert_of_notMem h₂e,
    Set.sdiff_singleton_eq_self, h₀, h₁, h₂e, h₂f] using
      (count_lt_different he hf (P.edges_nonempty 2))

/-- Two distinct marks on the first path give the same-path strict product inequality. -/
theorem graph_lt_same [Finite V] {e f : Sym2 V}
    (he : e ∈ P.edges 0) (hf : f ∈ P.edges 0) (hne : e ≠ f) :
    numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f} := by
  have hE := Set.singleton_subset_iff.mpr (P.edges_subset 0 he)
  have hF := Set.singleton_subset_iff.mpr (P.edges_subset 0 hf)
  have hEF := Set.insert_subset (P.edges_subset 0 he) hF
  rw [P.numForests_eq_count hEF, P.numForests_eq_count (Set.empty_subset _),
    P.numForests_eq_count hE, P.numForests_eq_count hF]
  have h₁e := P.not_mem_other (i := 1) (j := 0) (by decide) he
  have h₁f := P.not_mem_other (i := 1) (j := 0) (by decide) hf
  have h₂e := P.not_mem_other (i := 2) (j := 0) (by decide) he
  have h₂f := P.not_mem_other (i := 2) (j := 0) (by decide) hf
  simpa [Set.sdiff_insert_of_notMem h₁e, Set.sdiff_insert_of_notMem h₂e,
    Set.sdiff_singleton_eq_self, h₁e, h₁f, h₂e, h₂f] using
      (count_lt_same he hf hne (P.edges_nonempty 1) (P.edges_nonempty 2))

/-- Every pair of distinct theta graph edges is strictly negatively correlated. -/
theorem graph_lt [Finite V] (P : Presentation G u v)
    {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (hne : e ≠ f) :
    numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f} := by
  obtain ⟨i, hi⟩ := P.cover he
  obtain ⟨j, hj⟩ := P.cover hf
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hσ : σ 0 = i := Equiv.swap_apply_left _ _
  change e ∈ P.edges i at hi
  change f ∈ P.edges j at hj
  by_cases hij : i = j
  · subst j
    exact (P.reindex σ).graph_lt_same
      (show e ∈ P.edges (σ 0) from hσ ▸ hi)
      (show f ∈ P.edges (σ 0) from hσ ▸ hj) hne
  · let l := σ.symm j
    have hl : l ≠ 0 := by
      intro h
      exact hij (hσ.symm.trans (h ▸ σ.apply_symm_apply j))
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 l
    have ht₀ : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hl.symm
    have ht₁ : τ 1 = l := Equiv.swap_apply_left _ _
    have h₀ : (τ.trans σ) 0 = i := by
      change σ (τ 0) = i
      rw [ht₀, hσ]
    have h₁ : (τ.trans σ) 1 = j := by
      change σ (τ 1) = j
      rw [ht₁, σ.apply_symm_apply]
    exact (P.reindex (τ.trans σ)).graph_lt_different
      (show e ∈ P.edges ((τ.trans σ) 0) from h₀ ▸ hi)
      (show f ∈ P.edges ((τ.trans σ) 1) from h₁ ▸ hj)

end ThetaForests.Presentation

namespace ThetaForests

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

/-- The overlap case restricted to graphs that have no theta presentation. -/
def NonThetaOverlap : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → ¬ G.IsBridge e → ¬ G.IsBridge f →
    (∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    (∀ v (p : G.Walk v v), p.IsCycle → e ∈ p.edges → f ∈ p.edges →
      ¬ (∀ u (q : G.Walk u u), q.IsCycle → (∃ x ∈ p.edges, x ∈ q.edges) →
        ∀ x, x ∈ q.edges ↔ x ∈ p.edges)) →
    (¬ ∃ u v, Nonempty (Presentation G u v)) →
    numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

/-- The non-theta overlap case suffices for the previous reduction's full overlap case. -/
theorem overlap_of_nonTheta (h : NonThetaOverlap) :
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 := by
  classical
  intro V _ G e f he hf hne hbe hbf hcommon hoverlap
  by_cases ht : ∃ u v, Nonempty (Presentation G u v)
  · obtain ⟨u, v, ⟨P⟩⟩ := ht
    exact (P.graph_lt he hf hne).le
  · exact h V G e f he hf hne hbe hbf hcommon hoverlap ht

end ThetaForests

#print axioms ThetaForests.Presentation.numForests_eq_int
#print axioms ThetaForests.Presentation.graph_lt
#print axioms ThetaForests.overlap_of_nonTheta
