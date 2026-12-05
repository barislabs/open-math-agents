import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Packing and hitting rooted subtrees

For any finite family of rooted subtrees, repeatedly choose one whose root is
deepest. Its root meets every remaining subtree that intersects it. This gives
a disjoint packing and a transversal of the same size. Taking the union of
guards at the chosen roots transfers the result to another family of sets.

Credit: AI agents by Baris Ari.
-/

namespace DirectedCyclePacking

/-- Every hitting set contains at least one distinct point per packed set. -/
theorem packing_le_hitting {ι α : Type*} (support : ι → Set α) (p : Finset ι) (t : Finset α)
    (hp : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → Disjoint (support i) (support j))
    (ht : ∀ i ∈ p, ∃ x ∈ t, x ∈ support i) : p.card ≤ t.card := by
  classical
  choose f hft hfs using ht
  apply Finset.card_le_card_of_injective (f := fun i => ⟨f i i.2, hft i i.2⟩)
  intro i j heq
  apply Subtype.ext
  by_contra hne
  have h : f i i.2 = f j j.2 := congrArg Subtype.val heq
  exact Set.disjoint_left.mp (hp i i.2 j j.2 hne) (hfs i i.2) (h ▸ hfs j j.2)

/-- If a deepest intersecting root hits both sets, greedy selection is optimal. -/
theorem greedy_packing_hitting {ι α : Type*} (support : ι → Set α) (top : ι → α)
    (rank : ι → ℕ) (htop : ∀ i, top i ∈ support i)
    (hdeepest : ∀ i j, rank j ≤ rank i → ¬Disjoint (support i) (support j) → top i ∈ support j)
    (s : Finset ι) :
    ∃ p ⊆ s, (∀ i ∈ p, ∀ j ∈ p, i ≠ j → Disjoint (support i) (support j)) ∧
      ∃ t : Finset α, t.card = p.card ∧ ∀ i ∈ s, ∃ a ∈ t, a ∈ support i := by
  classical
  change ∃ p ⊆ s, (p : Set ι).PairwiseDisjoint support ∧ _
  refine s.strongInductionOn ?_
  intro s ih
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := s.exists_max_image rank hs
    let remaining := s.filter fun j => Disjoint (support i) (support j)
    have hir : i ∉ remaining := fun h =>
      Set.disjoint_left.mp (Finset.mem_filter.mp h).2 (htop i) (htop i)
    have hr : remaining ⊂ s := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
      ⟨i, hi, hir⟩
    obtain ⟨p, hpr, hpack, t, hcard, hhit⟩ := ih remaining hr
    have hip : i ∉ p := fun h => hir (hpr h)
    have hp : insert i p ⊆ s := Finset.insert_subset hi (hpr.trans hr.subset)
    have hpack' : (↑(insert i p) : Set ι).PairwiseDisjoint support := by
      rw [Finset.coe_insert]
      exact hpack.insert_of_notMem hip fun _ hj => (Finset.mem_filter.mp (hpr hj)).2
    have hhit' : ∀ j ∈ s, ∃ a ∈ insert (top i) t, a ∈ support j := by
      intro j hj
      by_cases hd : Disjoint (support i) (support j)
      · obtain ⟨a, hat, ha⟩ := hhit j (Finset.mem_filter.mpr ⟨hj, hd⟩)
        exact ⟨a, Finset.mem_insert_of_mem hat, ha⟩
      · exact ⟨top i, Finset.mem_insert_self _ _, hdeepest i j (hmax j hj) hd⟩
    refine ⟨insert i p, hp, hpack', insert (top i) t, le_antisymm ?_ ?_, hhit'⟩
    · exact (Finset.card_insert_le _ _).trans (by simp [hip, hcard])
    · exact packing_le_hitting support _ _ @hpack' (fun j hj => hhit' j (hp hj))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨∅, by simp, by simp, ∅, rfl, by simp⟩

/-- In a rooted tree, the deepest root of two intersecting subtrees lies in both. -/
theorem rooted_packing_hitting {ι α : Type*} [PartialOrder α] (support : ι → Set α)
    (top : ι → α) (depth : α → ℕ) (hdepth : StrictMono depth)
    (hchain : ∀ {x y z : α}, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x)
    (htop : ∀ i, top i ∈ support i) (hmin : ∀ i {x}, x ∈ support i → top i ≤ x)
    (hinterval : ∀ i {x y}, top i ≤ x → x ≤ y → y ∈ support i → x ∈ support i)
    (s : Finset ι) :
    ∃ p ⊆ s, (∀ i ∈ p, ∀ j ∈ p, i ≠ j → Disjoint (support i) (support j)) ∧
      ∃ t : Finset α, t.card = p.card ∧ ∀ i ∈ s, ∃ a ∈ t, a ∈ support i := by
  refine greedy_packing_hitting support top (depth ∘ top) htop (fun i j hr hd => ?_) s
  obtain ⟨x, hxi, hxj⟩ := Set.not_disjoint_iff.mp hd
  have hle : top j ≤ top i := by
    rcases hchain (hmin i hxi) (hmin j hxj) with hij | hji
    · by_contra hn
      exact (not_lt_of_ge hr) (hdepth (lt_of_le_not_ge hij hn))
    · exact hji
  exact hinterval j hle (hmin i hxi) hxj

/-- A guarded rooted-subtree representation yields a packing or a bounded hitting set. -/
theorem guarded_packing_or_hitting {ι α V : Type*} [PartialOrder α]
    (support : ι → Set α) (top : ι → α) (depth : α → ℕ) (hdepth : StrictMono depth)
    (hchain : ∀ {x y z : α}, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x)
    (htop : ∀ i, top i ∈ support i) (hmin : ∀ i {x}, x ∈ support i → top i ≤ x)
    (hinterval : ∀ i {x y}, top i ≤ x → x ≤ y → y ∈ support i → x ∈ support i)
    (vertices : ι → Set V) (home : V → α) (guard : α → Finset V) (w n : ℕ)
    (hhome : ∀ i {v}, v ∈ vertices i → home v ∈ support i)
    (hguard : ∀ i {a}, a ∈ support i → ∃ v ∈ guard a, v ∈ vertices i)
    (hwidth : ∀ a, (guard a).card ≤ w) (s : Finset ι) :
    (∃ p ⊆ s, n ≤ p.card ∧ ∀ i ∈ p, ∀ j ∈ p, i ≠ j → Disjoint (vertices i) (vertices j)) ∨
      (∃ t : Finset V, t.card ≤ (n - 1) * w ∧ ∀ i ∈ s, ∃ v ∈ t, v ∈ vertices i) := by
  classical
  obtain ⟨p, hp, hpack, t, ht, hhit⟩ :=
    rooted_packing_hitting support top depth hdepth hchain htop hmin hinterval s
  by_cases hn : n ≤ p.card
  · exact Or.inl ⟨p, hp, hn, fun i hi j hj hne => Set.disjoint_left.mpr fun v hvi hvj =>
      Set.disjoint_left.mp (hpack i hi j hj hne) (hhome i hvi) (hhome j hvj)⟩
  · refine Or.inr ⟨t.biUnion guard, ?_, ?_⟩
    · have hcount : t.card ≤ n - 1 := by rw [ht]; omega
      exact (Finset.card_biUnion_le_card_mul t guard w (fun a _ => hwidth a)).trans
        (Nat.mul_le_mul_right w hcount)
    · intro i hi
      obtain ⟨a, ha, has⟩ := hhit i hi
      obtain ⟨v, hv, hvs⟩ := hguard i has
      exact ⟨v, Finset.mem_biUnion.mpr ⟨a, ha, hv⟩, hvs⟩

end DirectedCyclePacking
