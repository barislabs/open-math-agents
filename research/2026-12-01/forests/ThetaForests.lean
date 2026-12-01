import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting forests in a theta graph

Choose omitted edges separately on each path. At least two of the three omission sets
must be nonempty. The four possible patterns give the exact count, and the products
of the marked counts differ by explicit positive quantities.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace ThetaForests

open Set

variable {α : Type*}

/-- Omitted edge sets on the three paths, with at least two incomplete paths. -/
def omissions (A B C : Set α) : Set (Set α × Set α × Set α) :=
  {T | T.1 ⊆ A ∧ T.2.1 ⊆ B ∧ T.2.2 ⊆ C ∧
    ((T.1.Nonempty ∧ T.2.1.Nonempty) ∨ (T.1.Nonempty ∧ T.2.2.Nonempty) ∨
      (T.2.1.Nonempty ∧ T.2.2.Nonempty))}

/-- The number of admissible omissions when the arguments are the sets of free edges. -/
noncomputable def count (A B C : Set α) : ℕ := (omissions A B C).ncard

/-- Nonempty subsets of the free edges on one path. -/
private def incomplete (A : Set α) : Set (Set α) := 𝒫 A \ {∅}

/-- Partition by the set of incomplete paths. -/
theorem count_eq [Finite α] (A B C : Set α) :
    count A B C =
      let x := 2 ^ A.ncard - 1
      let y := 2 ^ B.ncard - 1
      let z := 2 ^ C.ncard - 1
      x * (y * z) + x * y + x * z + y * z := by
  let X := incomplete A
  let Y := incomplete B
  let Z := incomplete C
  let E : Set (Set α) := {∅}
  let P := X ×ˢ (Y ×ˢ Z)
  let Q := X ×ˢ (Y ×ˢ E)
  let R := X ×ˢ (E ×ˢ Z)
  let S := E ×ˢ (Y ×ˢ Z)
  have part : omissions A B C = P ∪ Q ∪ R ∪ S := by
    ext T
    simp only [omissions, mem_ofPred_eq, P, Q, R, S, X, Y, Z, E, incomplete, mem_union,
      mem_prod, mem_sdiff, mem_powerset_iff, mem_singleton_iff]
    simp only [← Set.nonempty_iff_ne_empty]
    by_cases a : T.1 = ∅ <;> by_cases b : T.2.1 = ∅ <;> by_cases c : T.2.2 = ∅ <;>
      simp_all [Set.nonempty_iff_ne_empty]
  have sep (D : Set α) (U : Set α) : U ∈ incomplete D → U ≠ ∅ := fun h => h.2
  have pq : Disjoint P Q :=
    Set.disjoint_left.mpr fun _ hp hq => sep C _ hp.2.2 hq.2.2
  have pqr : Disjoint (P ∪ Q) R := by
    apply Set.disjoint_left.mpr
    rintro T (h | h) hr
    · exact sep B _ h.2.1 hr.2.1
    · exact sep B _ h.2.1 hr.2.1
  have pqrs : Disjoint (P ∪ Q ∪ R) S := by
    apply Set.disjoint_left.mpr
    rintro T ((h | h) | h) hs
    · exact sep A _ h.1 hs.1
    · exact sep A _ h.1 hs.1
    · exact sep A _ h.1 hs.1
  have card (D : Set α) : (incomplete D).ncard = 2 ^ D.ncard - 1 := by
    rw [incomplete, Set.ncard_sdiff_singleton_of_mem (Set.empty_subset D), Set.ncard_powerset]
  rw [count, part, Set.ncard_union_eq pqrs, Set.ncard_union_eq pqr, Set.ncard_union_eq pq]
  simp only [P, Q, R, S, E, X, Y, Z, Set.ncard_prod, Set.ncard_singleton, card, mul_one, one_mul]

/-- Integer form of the exact count, suitable for differences of products. -/
theorem count_eq_int [Finite α] (A B C : Set α) :
    (count A B C : ℤ) =
      2 ^ A.ncard * 2 ^ B.ncard * 2 ^ C.ncard - 2 ^ A.ncard - 2 ^ B.ncard - 2 ^ C.ncard + 2 := by
  have pow_ge (n : ℕ) : 1 ≤ (2 : ℕ) ^ n := by
    have : 0 < (2 : ℕ) ^ n := by positivity
    omega
  rw [count_eq]
  push_cast [Nat.cast_sub (pow_ge _)]
  ring

/-- Removing a specified free edge halves the number of subsets of that path. -/
private theorem pow_remove [Finite α] {A : Set α} {e : α} (he : e ∈ A) :
    (2 : ℤ) ^ A.ncard = 2 * 2 ^ (A \ {e}).ncard := by
  nth_rw 1 [← Set.ncard_sdiff_singleton_add_one he]
  rw [pow_succ, mul_comm]

/-- The difference of the products of counts for two marks on different paths. -/
theorem gap_different [Finite α] {A B C : Set α} {e f : α} (he : e ∈ A) (hf : f ∈ B) :
    (count (A \ {e}) B C : ℤ) * count A (B \ {f}) C -
        (count (A \ {e}) (B \ {f}) C : ℤ) * count A B C =
      2 ^ (A \ {e}).ncard * 2 ^ (B \ {f}).ncard * (2 ^ C.ncard - 1) ^ 2 := by
  simp only [count_eq_int, pow_remove he, pow_remove hf]
  ring

/-- The difference of the products of counts for two distinct marks on the same path. -/
theorem gap_same [Finite α] {A B C : Set α} {e f : α} (he : e ∈ A) (hf : f ∈ A)
    (hne : e ≠ f) :
    (count (A \ {e}) B C : ℤ) * count (A \ {f}) B C -
        (count (A \ {e, f}) B C : ℤ) * count A B C =
      2 ^ (A \ {e, f}).ncard * (2 ^ B.ncard * 2 ^ C.ncard - 1) *
        (2 ^ B.ncard + 2 ^ C.ncard - 2) := by
  have hfe : f ∈ A \ {e} := ⟨hf, by simpa using hne.symm⟩
  have hef : e ∈ A \ {f} := ⟨he, by simpa using hne⟩
  have h₁ : (A \ {e}) \ {f} = A \ {e, f} := by
    ext x
    simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
    tauto
  have h₂ : (A \ {f}) \ {e} = A \ {e, f} := by
    ext x
    simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
    tauto
  simp only [count_eq_int, pow_remove he, pow_remove hfe, pow_remove hef, h₁, h₂]
  ring

/-- Marks on different paths have strict negative correlation if the third path has edges. -/
theorem count_lt_different [Finite α] {A B C : Set α} {e f : α}
    (he : e ∈ A) (hf : f ∈ B) (hc : C.Nonempty) :
    count (A \ {e}) (B \ {f}) C * count A B C <
      count (A \ {e}) B C * count A (B \ {f}) C := by
  have hc' : 1 < (2 : ℤ) ^ C.ncard :=
    one_lt_pow₀ (by decide) ((Set.ncard_pos (s := C)).mpr hc).ne'
  have hg := gap_different (C := C) he hf
  have hp : 0 < (2 : ℤ) ^ (A \ {e}).ncard * 2 ^ (B \ {f}).ncard *
      (2 ^ C.ncard - 1) ^ 2 :=
    mul_pos (by positivity) (pow_pos (sub_pos.mpr hc') _)
  exact_mod_cast (sub_pos.mp (hg.symm ▸ hp))

/-- Distinct marks on one path have strict negative correlation if the other paths have edges. -/
theorem count_lt_same [Finite α] {A B C : Set α} {e f : α}
    (he : e ∈ A) (hf : f ∈ A) (hne : e ≠ f) (hb : B.Nonempty) (hc : C.Nonempty) :
    count (A \ {e, f}) B C * count A B C <
      count (A \ {e}) B C * count (A \ {f}) B C := by
  have hb' : 1 < (2 : ℤ) ^ B.ncard :=
    one_lt_pow₀ (by decide) ((Set.ncard_pos (s := B)).mpr hb).ne'
  have hc' : 1 < (2 : ℤ) ^ C.ncard :=
    one_lt_pow₀ (by decide) ((Set.ncard_pos (s := C)).mpr hc).ne'
  have hprod : 1 < (2 : ℤ) ^ B.ncard * 2 ^ C.ncard :=
    hb'.trans_le (le_mul_of_one_le_right (by positivity) hc'.le)
  have hg := gap_same (B := B) (C := C) he hf hne
  have hp : 0 < (2 : ℤ) ^ (A \ {e, f}).ncard * (2 ^ B.ncard * 2 ^ C.ncard - 1) *
      (2 ^ B.ncard + 2 ^ C.ncard - 2) :=
    mul_pos (mul_pos (by positivity) (sub_pos.mpr hprod)) (by omega)
  exact_mod_cast (sub_pos.mp (hg.symm ▸ hp))

end ThetaForests

#print axioms ThetaForests.count_eq
#print axioms ThetaForests.count_lt_different
#print axioms ThetaForests.count_lt_same
