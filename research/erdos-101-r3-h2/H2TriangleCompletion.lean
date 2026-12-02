import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Finite support bounds used when completing the anchor-pair graph by
triangles. The generic placement of the anchors is a separate argument.
Research by AI agents by Baris Ari. -/

namespace H2TriangleCompletion

open scoped Classical

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- A five-label pattern completed by a new support containing `a` requires
an old support containing `a` and the new support's two partner labels.
Each old support through `a` forbids at most three partners. -/
theorem five_pattern_partner_count (old bad : Finset (Finset α)) (a : α)
    (old_size : ∀ h ∈ old, h.card = 4)
    (covered : ∀ f ∈ bad, f.card = 2 ∧ ∃ h ∈ old, a ∈ h ∧ f ⊆ h.erase a) :
    bad.card ≤ 3 * (old.filter fun h => a ∈ h).card := by
  let through := old.filter fun h => a ∈ h
  let choices (h : Finset α) := (h.erase a).powersetCard 2
  have incl : bad ⊆ through.biUnion choices := by
    intro f hf
    obtain ⟨hs, h, hh, ha, hf'⟩ := covered f hf
    exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, ha⟩,
      Finset.mem_powersetCard.mpr ⟨hf', hs⟩⟩
  have hchoices (h : Finset α) (hh : h ∈ through) : (choices h).card = 3 := by
    obtain ⟨hold, ha⟩ := Finset.mem_filter.mp hh
    simp [choices, Finset.card_erase_of_mem ha, old_size h hold]
  calc
    _ ≤ (through.biUnion choices).card := Finset.card_le_card incl
    _ ≤ ∑ h ∈ through, (choices h).card := Finset.card_biUnion_le
    _ = ∑ _h ∈ through, 3 := Finset.sum_congr rfl hchoices
    _ = _ := by simp [mul_comm, through]

/-- Distinct pairs of pairwise disjoint secants produce four-label supports
which share at most two labels. This applies to the four supports introduced
by switching secants between blocks on disjoint labels. -/
theorem switch_support_overlap (E : ι → Finset α) (size : ∀ i, (E i).card = 2)
    (apart : Pairwise fun i j => Disjoint (E i) (E j)) (s t : Finset ι)
    (hs : s.card = 2) (ht : t.card = 2) (hst : s ≠ t) :
    (s.biUnion E ∩ t.biUnion E).card ≤ 2 := by
  have inter : s.biUnion E ∩ t.biUnion E = (s ∩ t).biUnion E := by
    ext x
    constructor
    · intro hx
      obtain ⟨xs, xt⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp xs
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp xt
      have eq : i = j := by_contra fun ne => Finset.disjoint_left.mp (apart ne) hxi hxj
      subst j
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, hj⟩, hxi⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨his, hit⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, his, hxi⟩,
        Finset.mem_biUnion.mpr ⟨i, hit, hxi⟩⟩
  have hone : (s ∩ t).card ≤ 1 := by
    by_contra! not_one
    have left : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have right : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hst (left.symm.trans right)
  calc
    _ = ((s ∩ t).biUnion E).card := congrArg Finset.card inter
    _ ≤ ∑ i ∈ s ∩ t, (E i).card := Finset.card_biUnion_le
    _ = 2 * (s ∩ t).card := by simp [size, mul_comm]
    _ ≤ 2 := by omega

/-- Within a five-label set any two of its four-label supports share at
least three labels. A switch therefore cannot add two supports of the same
five-label obstruction. -/
theorem cannot_share_five (S U V : Finset α) (cap : S.card ≤ 5)
    (hU : U.card = 4) (hV : V.card = 4) (u : U ⊆ S) (v : V ⊆ S)
    (overlap : (U ∩ V).card ≤ 2) : False := by
  have union_bound := (Finset.card_le_card (Finset.union_subset u v)).trans cap
  have sizes := Finset.card_union_add_card_inter U V
  omega

/-- If five points each carry at most four fresh labels, some fresh label
must occur at most three times under the support exclusions of the
completion. Empty supports represent old points. -/
theorem fresh_support_cluster_impossible (W : Fin 5 → Finset α)
    (fresh : ∃ i, (W i).Nonempty) (cap : ∀ i, (W i).card ≤ 4)
    (common : ∀ a ∈ Finset.univ.biUnion W,
      4 ≤ (Finset.univ.filter fun i => a ∈ W i).card)
    (one : ∀ U : Finset α, U.card = 1 → (Finset.univ.filter fun i => W i = U).card ≤ 1)
    (two : ∀ U : Finset α, U.card = 2 → (Finset.univ.filter fun i => W i = U).card ≤ 2)
    (unique : ∀ i j, 3 ≤ (W i).card → W i = W j → i = j)
    (noncontain : ∀ i j, (W i).card = 3 → (W j).card = 4 → ¬ W i ⊆ W j)
    (nofive : ∀ U : Finset α, U.card = 5 → Finset.univ.image W ≠ U.powersetCard 4) : False := by
  let U := Finset.univ.biUnion W
  let total := ∑ i, (W i).card
  have included (i : Fin 5) : W i ⊆ U := fun a ha =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩
  obtain ⟨i, a, ha⟩ := fresh
  have haU := included i ha
  have hpos : 0 < U.card := Finset.card_pos.mpr ⟨a, haU⟩
  have lower : 4 * U.card ≤ total := by
    let incident (i : Fin 5) (a : α) := a ∈ W i
    have left (i : Fin 5) : U.bipartiteAbove incident i = W i := by
      ext a
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨included i h, h⟩⟩
    calc
      _ = ∑ _a ∈ U, 4 := by simp [mul_comm]
      _ ≤ ∑ a ∈ U, (Finset.univ.bipartiteBelow incident a).card := Finset.sum_le_sum common
      _ = ∑ i : Fin 5, (U.bipartiteAbove incident i).card :=
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow incident).symm
      _ = total := by simp [left, total]
  have upper : total ≤ 20 := by
    calc
      _ ≤ ∑ _i : Fin 5, 4 := Finset.sum_le_sum fun i _ => cap i
      _ = _ := by simp
  have bound (base extra : ℕ) (well : Finset (Fin 5))
      (sizes : ∀ i, (W i).card ≤ base + (if i ∈ well then extra else 0)) :
      total ≤ 5 * base + well.card * extra := by
    calc
      _ ≤ ∑ i : Fin 5, (base + (if i ∈ well then extra else 0)) :=
        Finset.sum_le_sum fun i _ => sizes i
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_mem, mul_comm]
  let full := Finset.univ.filter fun i => W i = U
  have size_le (i : Fin 5) : (W i).card ≤ U.card := Finset.card_le_card (included i)
  have small (i : Fin 5) (hi : i ∉ full) : (W i).card < U.card := by
    apply lt_of_le_of_ne (size_le i)
    intro eq
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.eq_of_subset_of_card_le (included i) eq.ge⟩)
  have almost_full (n : ℕ) (hUn : U.card = n + 1) : total ≤ 5 * n + full.card := by
    simpa using bound n 1 full (fun i => by
      by_cases hi : i ∈ full
      · rw [if_pos hi, ← hUn]
        exact size_le i
      · rw [if_neg hi, add_zero]
        have hs := small i hi
        omega)
  have uniq_full (h : 3 ≤ U.card) : full.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    exact unique i j (by simpa [h₁] using h) (h₁.trans h₂.symm)
  have cases : U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 5 := by omega
  rcases cases with h | h | h | h | h
  · have hfull : full.card ≤ 1 := one U h
    have htotal := almost_full 0 h
    omega
  · have hfull : full.card ≤ 2 := two U h
    have htotal := almost_full 1 h
    omega
  · have hfull := uniq_full (by omega)
    have htotal := almost_full 2 h
    omega
  · by_cases hf : full.Nonempty
    · obtain ⟨j, hj⟩ := hf
      have hj' := (Finset.mem_filter.mp hj).2
      have hcardj : (W j).card = 4 := hj' ▸ h
      have htotal := bound 2 2 full (fun i => by
        by_cases hi : i ∈ full
        · simpa [hi] using cap i
        · rw [if_neg hi, add_zero]
          have hs := small i hi
          by_contra! big
          have hthree : (W i).card = 3 := by omega
          exact noncontain i j hthree hcardj (hj' ▸ included i))
      have hfull := uniq_full (by omega)
      omega
    · have hfull : full.card = 0 := Finset.not_nonempty_iff_eq_empty.mp hf ▸ rfl
      have htotal := almost_full 3 h
      omega
  · have all_four (i : Fin 5) : (W i).card = 4 := by
      by_contra ne
      have lt : (W i).card < 4 := lt_of_le_of_ne (cap i) ne
      have hsum : total < ∑ _i : Fin 5, 4 :=
        Finset.sum_lt_sum (fun j _ => cap j) ⟨i, Finset.mem_univ _, lt⟩
      simp at hsum
      omega
    have hinj : Function.Injective W := fun i j eq => unique i j (by simp [all_four]) eq
    apply nofive U h
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_powersetCard.mpr ⟨included i, all_four i⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard, h]
      decide

/-- A four-point line mixing old and fresh points cannot escape the
private-variable argument when no nonempty support occurs three times. -/
theorem mixed_four_support_impossible (W : Fin 4 → Finset α)
    (old : ∃ i, W i = ∅) (fresh : ∃ i, (W i).Nonempty)
    (common : ∀ a ∈ Finset.univ.biUnion W,
      3 ≤ (Finset.univ.filter fun i => a ∈ W i).card)
    (repeat_le : ∀ U : Finset α, U.Nonempty → (Finset.univ.filter fun i => W i = U).card ≤ 2) :
    False := by
  obtain ⟨i, hi⟩ := old
  obtain ⟨j, a, ha⟩ := fresh
  let rest : Finset (Fin 4) := Finset.univ.erase i
  let U := Finset.univ.biUnion W
  have hrest : rest.card = 3 := by simp [rest]
  have hU : U.Nonempty := ⟨a, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩⟩
  have occurs (x : α) (hx : x ∈ U) : (Finset.univ.filter fun j => x ∈ W j) = rest := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨_, hm⟩ := Finset.mem_filter.mp hj
      have ne : j ≠ i := by
        rintro rfl
        simp [hi] at hm
      exact Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩
    · simpa only [hrest] using common x hx
  have sub : rest ⊆ Finset.univ.filter fun j => W j = U := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext x
    exact ⟨fun h => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩,
      fun hx => (Finset.mem_filter.mp (show j ∈ Finset.univ.filter (fun j => x ∈ W j) from
        (occurs x hx).symm ▸ hj)).2⟩
  have hc := (Finset.card_le_card sub).trans (repeat_le U hU)
  omega

#print axioms five_pattern_partner_count
#print axioms switch_support_overlap
#print axioms cannot_share_five
#print axioms fresh_support_cluster_impossible
#print axioms mixed_four_support_impossible

end H2TriangleCompletion
