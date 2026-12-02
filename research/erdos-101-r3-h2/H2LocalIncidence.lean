import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-! Finite incidence accounting for a local-realisation obstruction.
Selected incidences need only be genuine block memberships. Expansion of every
old block union by 2e+k excludes degree-three cores even with small defects.
Research by AI agents by Baris Ari. -/
namespace H2LocalIncidence
open scoped Classical
set_option maxHeartbeats 0

def deficit {ι : Type*} (S : Finset ι) (degree : ι→ℕ) : ℕ :=
  ∑ i∈S, (3-degree i)

noncomputable def incidenceCount {ι α : Type*} (E : Finset ι) (V : Finset α)
    (r : ι→α→Prop) : ℕ := ∑ i∈E, (V.filter (r i)).card

theorem degree_budget {ι : Type*} (S : Finset ι) (d : ι→ℕ) :
    3*S.card ≤ (∑ i∈S,d i)+deficit S d := by
  have h : ∀ i∈S,3≤d i+(3-d i) := by intros; omega
  simpa [deficit,Finset.sum_add_distrib,Nat.mul_comm] using Finset.sum_le_sum h

theorem deficit_charged {ι : Type*} (S C : Finset ι) (d : ι→ℕ)
    (charged : ∀ i∈S,3≤d i+(if i∈C then 1 else 0)) : deficit S d≤C.card := by
  classical
  have point : ∀ i∈S,3-d i≤(if i∈C then 1 else 0) := by
    intro i hi
    have h := charged i hi
    split_ifs at h ⊢ <;> omega
  calc deficit S d ≤ ∑ i∈S,(if i∈C then 1 else 0) := Finset.sum_le_sum point
       _ = (S ∩ C).card := by simp
       _ ≤ C.card := Finset.card_le_card Finset.inter_subset_right

/-- Actual selected incidences counted from either side of the bipartite graph. -/
theorem incidence_sides {ι α : Type*} (E : Finset ι) (V : Finset α) (r : ι→α→Prop) :
    incidenceCount E V r = ∑ p∈V,(E.filter (fun i => r i p)).card := by
  classical
  exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=E) (t:=V) r

/-- Repeated selected memberships save vertices in the actual block union.
No disjointness, linearity or lower degree is assumed in this accounting. -/
theorem union_accounting {ι α : Type*} (E : Finset ι) (V : Finset α)
    (blocks : ι→Finset α) (r : ι→α→Prop)
    (size : ∀ i∈E,(blocks i).card≤4)
    (valid : ∀ i∈E,∀ p∈V,r i p → p∈blocks i) :
    (E.biUnion blocks).card+incidenceCount E V r ≤ 4*E.card+V.card := by
  classical
  let selected (i:ι) := V.filter (r i)
  let rest (i:ι) := blocks i \ selected i
  have sub (i) (hi:i∈E) : selected i⊆blocks i := by
    intro p hp
    obtain ⟨hpV,hpr⟩ := Finset.mem_filter.mp hp
    exact valid i hi p hpV hpr
  have sums : (∑ i∈E,(rest i).card)+incidenceCount E V r ≤ 4*E.card := by
    calc (∑ i∈E,(rest i).card)+incidenceCount E V r
         = ∑ i∈E,((rest i).card+(selected i).card) := Finset.sum_add_distrib.symm
         _ = ∑ i∈E,(blocks i).card := by
           apply Finset.sum_congr rfl
           intro i hi
           exact Finset.card_sdiff_add_card_eq_card (sub i hi)
         _ ≤ ∑ _i∈E,4 := Finset.sum_le_sum size
         _ = 4*E.card := by simp [Nat.mul_comm]
  have cover : E.biUnion blocks ⊆ V ∪ E.biUnion rest := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
    by_cases hpV : p∈V
    · exact Finset.mem_union_left _ hpV
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_sdiff.mpr ⟨hp, fun hs => hpV (Finset.mem_filter.mp hs).1⟩⟩)
  have bound : (E.biUnion blocks).card ≤ V.card+(∑ i∈E,(rest i).card) := calc
    _ ≤ (V ∪ E.biUnion rest).card := Finset.card_le_card cover
    _ ≤ V.card+(E.biUnion rest).card := Finset.card_union_le V (E.biUnion rest)
    _ ≤ V.card+(∑ i∈E,(rest i).card) := Nat.add_le_add_left Finset.card_biUnion_le _
  omega

/-- Every unit of surplus in the old-block union requires three weighted degree defects. -/
theorem necessary_defect {ι α : Type*} (E : Finset ι) (V : Finset α)
    (blocks : ι→Finset α) (r : ι→α→Prop)
    (size : ∀ i∈E,(blocks i).card≤4)
    (valid : ∀ i∈E,∀ p∈V,r i p → p∈blocks i)
    (surplus : ℕ) (expansion : 2*E.card+surplus≤(E.biUnion blocks).card) :
    3*surplus≤2*deficit E (fun i => (V.filter (r i)).card)+
      deficit V (fun p => (E.filter (fun i => r i p)).card) := by
  classical
  have account := union_accounting E V blocks r size valid
  have row := degree_budget E (fun i => (V.filter (r i)).card)
  have col := degree_budget V (fun p => (E.filter (fun i => r i p)).card)
  have double := incidence_sides E V r
  change 3*E.card ≤ incidenceCount E V r+_ at row
  rw [← double] at col
  omega

/-- The robust 3-core obstruction, allowing separate defect budgets. -/
theorem no_core {ι α : Type*} (E : Finset ι) (V : Finset α)
    (blocks : ι→Finset α) (r : ι→α→Prop)
    (size : ∀ i∈E,(blocks i).card≤4)
    (valid : ∀ i∈E,∀ p∈V,r i p → p∈blocks i)
    (surplus : ℕ) (expansion : 2*E.card+surplus≤(E.biUnion blocks).card)
    (a b : ℕ) (row : deficit E (fun i => (V.filter (r i)).card)≤a)
    (col : deficit V (fun p => (E.filter (fun i => r i p)).card)≤b)
    (small : 2*a+b<3*surplus) : False := by
  have h := necessary_defect E V blocks r size valid surplus expansion
  omega

/-- In particular an actual minimum-degree-three bipartite incidence core
cannot occur in such an expanded four-block system. -/
theorem no_three_core {ι α : Type*} (E : Finset ι) (V : Finset α)
    (blocks : ι→Finset α) (r : ι→α→Prop)
    (size : ∀ i∈E,(blocks i).card≤4)
    (valid : ∀ i∈E,∀ p∈V,r i p → p∈blocks i)
    (expansion : 2*E.card+2≤(E.biUnion blocks).card)
    (row : ∀ i∈E,3≤(V.filter (r i)).card)
    (col : ∀ p∈V,3≤(E.filter (fun i => r i p)).card) : False := by
  apply no_core E V blocks r size valid 2 expansion 0 0
  · simpa using deficit_charged E ∅ (fun i => (V.filter (r i)).card) (by simpa using row)
  · simpa using deficit_charged V ∅ (fun p => (E.filter (fun i => r i p)).card) (by simpa using col)
  · decide

/-- One auxiliary block with at most three selected vertices can supply
three missing point incidences, and still cannot create a 3-core. -/
theorem no_auxiliary_core {ι α : Type*} (E : Finset ι) (V auxiliary : Finset α)
    (blocks : ι→Finset α) (r : ι→α→Prop)
    (size : ∀ i∈E,(blocks i).card≤4)
    (valid : ∀ i∈E,∀ p∈V,r i p → p∈blocks i)
    (expansion : 2*E.card+2≤(E.biUnion blocks).card)
    (row : ∀ i∈E,3≤(V.filter (r i)).card)
    (col : ∀ p∈V,3≤(E.filter (fun i => r i p)).card+(if p∈auxiliary then 1 else 0))
    (auxSize : auxiliary.card≤3) : False := by
  apply no_core E V blocks r size valid 2 expansion 0 3
  · simpa using deficit_charged E ∅ (fun i => (V.filter (r i)).card) (by simpa using row)
  · exact (deficit_charged V auxiliary _ col).trans auxSize
  · decide

/-- Removing one incidence from a degree-three graph leaves at most one
unit of deficit on each side; this too is impossible. -/
theorem no_one_missing_core {ι α : Type*} (E : Finset ι) (V : Finset α)
    (blocks : ι→Finset α) (r : ι→α→Prop) (missingBlock : ι) (missingPoint : α)
    (size : ∀ i∈E,(blocks i).card≤4)
    (valid : ∀ i∈E,∀ p∈V,r i p → p∈blocks i)
    (expansion : 2*E.card+2≤(E.biUnion blocks).card)
    (row : ∀ i∈E,3≤(V.filter (r i)).card+(if i=missingBlock then 1 else 0))
    (col : ∀ p∈V,3≤(E.filter (fun i => r i p)).card+(if p=missingPoint then 1 else 0)) : False := by
  apply no_core E V blocks r size valid 2 expansion 1 1
  · simpa using deficit_charged E {missingBlock} (fun i => (V.filter (r i)).card) (by simpa using row)
  · simpa using deficit_charged V {missingPoint} (fun p => (E.filter (fun i => r i p)).card) (by simpa using col)
  · decide

#print axioms union_accounting
#print axioms necessary_defect
#print axioms no_three_core
#print axioms no_auxiliary_core
#print axioms no_one_missing_core
end H2LocalIncidence
