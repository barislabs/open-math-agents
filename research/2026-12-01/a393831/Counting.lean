import OMAStatements.S_oeis_a393831

/-!
# A393831: finite inclusion–exclusion with partial placements

AI agents by Baris Ari

Select fixed seats and preserved unordered edges. Assign distinct images to the seats
involved in those events. Every permitted assignment has a factorial number of completions.
-/

namespace A393831.Counting

open OMA.S_oeis_a393831
open scoped BigOperators

/-- Complete an injective partial placement by freely permuting the unused seats. -/
private theorem card_extensions {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : s ↪ α) :
    Nat.card {p : Equiv.Perm α // ∀ x : s, p x = f x} =
      (Fintype.card α - s.card).factorial := by
  classical
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair Subtype.val f
    Subtype.val_injective f.injective
  let e : {p : Equiv.Perm α // ∀ x : s, p x = f x} ≃
      {p : Equiv.Perm α // ∀ x : s, p x = x} :=
    (Equiv.mulLeft q⁻¹).subtypeEquiv fun p => forall_congr' fun x => by
      change p x = f x ↔ q.symm (p x) = x
      rw [q.symm_apply_eq, hq]
  let e' : {p : Equiv.Perm α // ∀ x : s, p x = x} ≃ Equiv.Perm {x // x ∉ s} :=
    (Equiv.subtypeEquivRight (fun _ => by simp)).trans
      (Equiv.Perm.subtypeEquivSubtypePerm (· ∉ s)).symm
  rw [Nat.card_congr (e.trans e'), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- Each input edge is written in increasing label order. Its images may have either order. -/
def Event (n : ℕ) := Fin n ⊕ {e : Fin n × Fin n // e.1 < e.2 ∧ Adjacent e.1 e.2}

noncomputable instance (n : ℕ) : Fintype (Event n) := by
  classical
  unfold Event
  infer_instance

/-- The seats mentioned in a forbidden event. -/
def seats {n : ℕ} : Event n → Finset (Fin n)
  | .inl x => {x}
  | .inr e => {e.val.1, e.val.2}

/-- The union of the seats mentioned in a family of forbidden events. -/
def domain {n : ℕ} (t : Finset (Event n)) : Finset (Fin n) := t.biUnion seats

/-- The condition imposed by a selected event, on a map defined at its seats. -/
def holds {n : ℕ} {s : Finset (Fin n)} (f : s → Fin n) (e : Event n)
    (h : seats e ⊆ s) : Prop :=
  match e with
  | .inl x => f ⟨x, h (by simp [seats])⟩ = x
  | .inr e => Adjacent (f ⟨e.val.1, h (by simp [seats])⟩)
      (f ⟨e.val.2, h (by simp [seats])⟩)

/-- An injective placement on the mentioned seats that realises every selected event. -/
def Placement {n : ℕ} (t : Finset (Event n)) :=
  {f : domain t ↪ Fin n // ∀ e (h : e ∈ t), holds f e (Finset.subset_biUnion_of_mem seats h)}

/-- A forbidden event on a full permutation. -/
def bad {n : ℕ} (p : Equiv.Perm (Fin n)) : Event n → Prop
  | .inl x => p x = x
  | .inr e => Adjacent (p e.val.1) (p e.val.2)

/-- Reversing the endpoints of an edge preserves adjacency. -/
private theorem adjacent_symm {n : ℕ} {x y : Fin n} (h : Adjacent x y) : Adjacent y x :=
  ⟨h.1.symm, h.2.symm⟩

/-- Avoiding the selected forbidden events is exactly the catalogue predicate. -/
private theorem admissible_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    IsAdmissible p ↔ ∀ e : Event n, ¬bad p e := by
  constructor
  · intro h e
    cases e with
    | inl x => exact h.1 x
    | inr e => exact h.2 _ _ e.property.2
  · intro h
    refine ⟨fun x => h (.inl x), fun x y hxy hp => ?_⟩
    rcases lt_or_gt_of_ne hxy.1 with hlt | hgt
    · exact h (.inr ⟨(x, y), hlt, hxy⟩) hp
    · exact h (.inr ⟨(y, x), hgt, adjacent_symm hxy⟩) (adjacent_symm hp)

/-- Membership in the intersection of finite event sets is pointwise membership. -/
private theorem mem_inf_iff {ι α : Type*} [Fintype α] [DecidableEq α]
    (t : Finset ι) (S : ι → Finset α) (p : α) : p ∈ t.inf S ↔ ∀ e ∈ t, p ∈ S e := by
  simp only [← Finset.singleton_subset_iff, Finset.le_inf_iff]

/-- Intersection counts factor into partial placements and their factorial completion count. -/
private theorem joint_count {n : ℕ} (t : Finset (Event n))
    (S : Event n → Finset (Equiv.Perm (Fin n)))
    (hS : ∀ e p, p ∈ S e ↔ bad p e) :
    (t.inf S).card = Nat.card (Placement t) * (n - (domain t).card).factorial := by
  classical
  have mem (p : Equiv.Perm (Fin n)) : p ∈ t.inf S ↔ ∀ e ∈ t, bad p e := by
    simp only [mem_inf_iff, hS]
  let restrict (p : ↥(t.inf S)) : Placement t :=
    ⟨(Function.Embedding.subtype (· ∈ domain t)).trans p.val.toEmbedding,
      fun e he => by cases e <;> exact (mem p.val).1 p.property _ he⟩
  let fiber (f : Placement t) : {p : ↥(t.inf S) // restrict p = f} ≃
      {p : Equiv.Perm (Fin n) // ∀ x : domain t, p x = f.val x} := by
    refine
      { toFun := fun p => ⟨p.val.val, fun x => ?_⟩
        invFun := fun p => ⟨⟨p.val, (mem p.val).2 ?_⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · exact congrArg (fun g : Placement t => g.val x) p.property
    · intro e he
      have this := f.property e he
      cases e <;> simpa [bad, holds, ← p.property] using this
    · exact Subtype.ext (Function.Embedding.ext p.property)
  let : Fintype (Placement t) := by unfold Placement; infer_instance
  rw [← Nat.card_eq_finsetCard, ← Nat.card_congr (Equiv.sigmaFiberEquiv restrict), Nat.card_sigma]
  simp_rw [fun f => Nat.card_congr (fiber f), card_extensions, Fintype.card_fin]
  simp [Nat.card_eq_fintype_card]

/-- An exact factorial-weighted inclusion–exclusion formula, for every circle size. -/
theorem count_eq_sum (n : ℕ) :
    (count n : ℤ) = ∑ t ∈ (Finset.univ : Finset (Event n)).powerset,
      (-1 : ℤ)^t.card * Nat.card (Placement t) * (n - (domain t).card).factorial := by
  classical
  let S (e : Event n) := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun p => bad p e)
  have hS (e : Event n) (p : Equiv.Perm (Fin n)) : p ∈ S e ↔ bad p e := by simp [S]
  have hg : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAdmissible) =
      (Finset.univ : Finset (Event n)).inf (fun e => (S e)ᶜ) := by
    ext p
    simp [mem_inf_iff, hS, admissible_iff]
  rw [count, hg, Finset.inclusion_exclusion_card_inf_compl]
  apply Finset.sum_congr rfl
  intro t _
  rw [joint_count t S hS, Nat.cast_mul, mul_assoc]

end A393831.Counting

#print axioms A393831.Counting.count_eq_sum
