import MultiPathWalks
import OMAStatements.S_opg_negative_association_in_uniform_forests

/-!
# Counting forests in a union of paths

Record the omitted edges of each path. An empty omission set is allowed on
at most one path. Label the choice by that path, or by `none` if every
omission set is nonempty, and count each labelled product.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace MultiPathForests

open Set SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
open scoped BigOperators

variable {I E : Type*}

/-- The omission choices contained in the given free edges, with at most one empty choice. -/
private def Choices (D : I → Set E) : Set (I → Set E) :=
  {T | (∀ i, T i ⊆ D i) ∧ ∀ ⦃i j⦄, i ≠ j → T i = ∅ → T j ≠ ∅}

/-- For a fixed label, each path contributes its own omission set. -/
private def LabelChoices (D : I → Set E) (k : Option I) (i : I) :=
  {T : Set E // T ⊆ D i ∧ (T = ∅ ↔ k = some i)}

/-- The label is uniquely determined by the family of omissions. -/
private noncomputable def labelledEquiv (D : I → Set E) :
    (Σ k : Option I, ∀ i, LabelChoices D k i) ≃ Choices D := by
  classical
  let toChoices (x : Σ k : Option I, ∀ i, LabelChoices D k i) : Choices D :=
    ⟨fun i => (x.2 i).1, fun i => (x.2 i).2.1, fun i j hij hi hj =>
      hij (Option.some.inj (((x.2 i).2.2.mp hi).symm.trans ((x.2 j).2.2.mp hj)))⟩
  apply Equiv.ofBijective toChoices
  constructor
  · rintro ⟨k, x⟩ ⟨l, y⟩ h
    have hxy (i : I) : (x i).1 = (y i).1 :=
      congrFun (congrArg Subtype.val h) i
    have hk : k = l := Option.ext fun i => by
      rw [← (x i).2.2, ← (y i).2.2, hxy i]
    subst l
    exact congrArg (Sigma.mk k) (funext fun i => Subtype.ext (hxy i))
  · intro T
    by_cases h : ∃ i, T.1 i = ∅
    · obtain ⟨i, hi⟩ := h
      refine ⟨⟨some i, fun j => ⟨T.1 j, T.2.1 j, ?_⟩⟩, rfl⟩
      exact ⟨fun hj => congrArg some (by by_contra hne; exact T.2.2 hne hi hj),
        fun he => Option.some.inj he ▸ hi⟩
    · exact ⟨⟨none, fun i => ⟨T.1 i, T.2.1 i,
        ⟨fun hi => (h ⟨i, hi⟩).elim, by simp⟩⟩⟩, rfl⟩

/-- A path with `n` free edges has `2^n - 1` nonempty omission sets. -/
private lemma card_labelChoices [DecidableEq I] [Finite E]
    (D : I → Set E) (k : Option I) (i : I) :
    Nat.card (LabelChoices D k i) =
      if k = some i then 1 else 2 ^ (D i).ncard - 1 := by
  classical
  change {T : Set E | T ⊆ D i ∧ (T = ∅ ↔ k = some i)}.ncard = _
  by_cases h : k = some i
  · rw [if_pos h]
    have he : {T : Set E | T ⊆ D i ∧ (T = ∅ ↔ k = some i)} = {∅} := by
      ext T
      simp only [mem_ofPred_eq, h, iff_true, mem_singleton_iff]
      exact ⟨And.right, fun hT => ⟨hT ▸ empty_subset _, hT⟩⟩
    rw [he, ncard_singleton]
  · rw [if_neg h]
    have he : {T : Set E | T ⊆ D i ∧ (T = ∅ ↔ k = some i)} = 𝒫 (D i) \ {∅} := by
      ext T
      simp [h]
    rw [he, ncard_sdiff_singleton_of_mem (empty_subset (D i)), ncard_powerset]

/-- The count on a finite index set with at most one empty omission set. -/
private lemma ncard_choices [Fintype I] [DecidableEq I] [Finite E] (D : I → Set E) :
    (Choices D).ncard =
      let b := fun i => 2 ^ (D i).ncard - 1
      (∏ i, b i) + ∑ i, ∏ j ∈ Finset.univ.erase i, b j := by
  classical
  have (k : Option I) (i : I) : Finite (LabelChoices D k i) :=
    inferInstanceAs (Finite {T : Set E // T ⊆ D i ∧ (T = ∅ ↔ k = some i)})
  change Nat.card (Choices D) = _
  rw [← Nat.card_congr (labelledEquiv D), Nat.card_sigma, Fintype.sum_option]
  simp only [Nat.card_pi, card_labelChoices, reduceCtorEq, if_false]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [if_true, mul_one]
  exact Finset.prod_congr rfl fun j hj => if_neg
    (fun h => (Finset.ne_of_mem_erase hj) (Option.some.inj h).symm)

namespace Presentation

variable {V : Type*} {G : SimpleGraph V} {u v : V} (P : Presentation I G u v)

/-- Each path uses only graph edges. -/
lemma edges_subset (i : I) : P.edges i ⊆ G.edgeSet :=
  (P.path i).edges_subset_edgeSet

/-- Every path is nonempty because the endpoints differ. -/
lemma edges_nonempty (i : I) : (P.edges i).Nonempty :=
  let ⟨e, he, _⟩ := P.first_edge i
  ⟨e, he⟩

/-- Restricting a forest's omitted edges to each path is a bijection. -/
private lemma numForests_eq_choices {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    numForests G S = (Choices fun i => P.edges i \ S).ncard := by
  classical
  unfold numForests
  apply Set.ncard_congr (fun F _ i => P.edges i \ F)
  · intro F hF
    refine ⟨fun i _ h => ⟨h.1, fun hs => h.2 (hF.2.2 hs)⟩, ?_⟩
    simpa only [ne_eq, Set.sdiff_eq_empty] using (P.acyclic_iff hF.1).mp hF.2.1
  · intro F H hF hH heq
    ext e
    by_cases he : e ∈ G.edgeSet
    · obtain ⟨i, hi⟩ := P.cover he
      have hh := congrArg (fun T : Set (Sym2 V) => e ∈ T) (congrFun heq i)
      have hi' : e ∈ P.edges i := hi
      simpa [hi'] using not_congr (Iff.of_eq hh)
    · exact iff_of_false (fun h => he (hF.1 h)) (fun h => he (hH.1 h))
  · intro T hT
    let F := G.edgeSet \ ⋃ i, T i
    have hFG : F ⊆ G.edgeSet := Set.sdiff_subset
    have hSF : S ⊆ F := by
      intro e he
      exact ⟨hS he, fun h => let ⟨i, hi⟩ := Set.mem_iUnion.mp h; (hT.1 i hi).2 he⟩
    have hr (i : I) : P.edges i \ F = T i := by
      ext e
      constructor
      · intro he
        have hh : e ∈ ⋃ j, T j := by
          by_contra hn
          exact he.2 ⟨P.edges_subset i he.1, hn⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hh
        have hij : i = j := by
          by_contra h
          exact Set.disjoint_left.mp (P.disjoint_edges h) he.1 (hT.1 j hj).1
        exact hij.symm ▸ hj
      · intro he
        exact ⟨(hT.1 i he).1, fun hf => hf.2 (Set.mem_iUnion.mpr ⟨i, he⟩)⟩
    refine ⟨F, ⟨hFG, (P.acyclic_iff hFG).mpr ?_, hSF⟩, funext hr⟩
    have hc := hT.2
    change ∀ ⦃i j⦄, i ≠ j → T i = ∅ → T j ≠ ∅ at hc
    simpa only [← hr, ne_eq, Set.sdiff_eq_empty] using hc

/-- The first product omits an edge from every path. Each summand keeps one path whole. -/
theorem numForests_eq [Fintype I] [DecidableEq I] [Finite V]
    {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    numForests G S =
      let b := fun i => 2 ^ (P.edges i \ S).ncard - 1
      (∏ i, b i) + ∑ i, ∏ j ∈ Finset.univ.erase i, b j :=
  (P.numForests_eq_choices hS).trans (ncard_choices _)

/-- With no paths, every admissible forced set leaves exactly the empty forest. -/
theorem numForests_of_isEmpty (P : Presentation I G u v) [IsEmpty I] [Fintype I] [Finite V]
    {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) : numForests G S = 1 := by
  classical
  rw [P.numForests_eq hS]
  simp [Finset.univ_eq_empty]

end Presentation
end MultiPathForests

#print axioms MultiPathForests.Presentation.numForests_eq
#print axioms MultiPathForests.Presentation.numForests_of_isEmpty
