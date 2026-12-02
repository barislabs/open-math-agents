import Mathlib

/-! Subgroup rectangles and their finite density extraction. The group lemmas
have no finiteness assumptions. The numerical lemma uses explicit row/column
budgets; disjoint finite rectangle classes give precisely these budgets. -/
namespace H2TorusRectangles
open scoped Classical
set_option maxHeartbeats 0

section Groups
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def rowKernel (R : AddSubgroup (A×B)) : AddSubgroup A where
  carrier := {a | (a,0) ∈ R}
  zero_mem' := by change ((0,0):A×B)∈R; exact R.zero_mem
  add_mem' := by intro a b ha hb; simpa using R.add_mem ha hb
  neg_mem' := by intro a ha; simpa using R.neg_mem ha

def columnKernel (R : AddSubgroup (A×B)) : AddSubgroup B where
  carrier := {b | (0,b) ∈ R}
  zero_mem' := by change ((0,0):A×B)∈R; exact R.zero_mem
  add_mem' := by intro a b ha hb; simpa using R.add_mem ha hb
  neg_mem' := by intro a ha; simpa using R.neg_mem ha

def cosetClass {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (a : G) : Set G :=
  {x | x-a ∈ H}

theorem cosetClass_eq_or_disjoint {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (a b : G) :
    cosetClass H a = cosetClass H b ∨ Disjoint (cosetClass H a) (cosetClass H b) := by
  by_cases hab : a-b∈H
  · left
    ext x
    constructor
    · intro hx
      change x-b∈H
      have hh := H.add_mem hx hab
      simpa only [sub_add_sub_cancel] using hh
    · intro hx
      change x-a∈H
      have hh := H.sub_mem hx hab
      convert hh using 1; abel
  · right
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    apply hab
    have hh := H.sub_mem hxb hxa
    convert hh using 1; abel

/-- A row meets the base column exactly when it lies in the base row coset. -/
theorem row_at_base (R : AddSubgroup (A×B)) {a a₀ : A} {b₀ : B}
    (base : (a₀,b₀)∈R) : (a,b₀)∈R ↔ a-a₀∈rowKernel R := by
  constructor
  · intro ha
    simpa [rowKernel] using R.sub_mem ha base
  · intro ha
    simpa [rowKernel] using R.add_mem ha base

theorem column_at_base (R : AddSubgroup (A×B)) {a₀ : A} {b b₀ : B}
    (base : (a₀,b₀)∈R) : (a₀,b)∈R ↔ b-b₀∈columnKernel R := by
  constructor
  · intro hb
    simpa [columnKernel] using R.sub_mem hb base
  · intro hb
    simpa [columnKernel] using R.add_mem hb base

/-- Three corners of a subgroup rectangle give its fourth corner. -/
theorem fourth_corner (R : AddSubgroup (A×B)) {a a₀ : A} {b b₀ : B}
    (base : (a₀,b₀)∈R) (row : (a,b₀)∈R) (column : (a₀,b)∈R) : (a,b)∈R := by
  have hh := R.sub_mem (R.add_mem row column) base
  convert hh using 1; ext <;> simp

/-- Every actual record supplies the full product of its two kernel cosets. -/
theorem full_rectangle (R : AddSubgroup (A×B)) {a a₀ : A} {b b₀ : B}
    (base : (a₀,b₀)∈R) (ha : a∈cosetClass (rowKernel R) a₀)
    (hb : b∈cosetClass (columnKernel R) b₀) : (a,b)∈R :=
  fourth_corner R base ((row_at_base R base).2 ha) ((column_at_base R base).2 hb)

/-- On subgroup records, row-coset agreement and column-coset agreement coincide. -/
theorem classes_agree (R : AddSubgroup (A×B)) {a a' : A} {b b' : B}
    (h : (a,b)∈R) (h' : (a',b')∈R) :
    a-a'∈rowKernel R ↔ b-b'∈columnKernel R := by
  have hd := R.sub_mem h h'
  constructor
  · intro ha
    have hh := R.sub_mem hd ha
    simpa [rowKernel, columnKernel] using hh
  · intro hb
    have hh := R.sub_mem hd hb
    simpa [rowKernel, columnKernel] using hh

/-- Thus the subgroup is a union of full rectangles, with both row and column
sets equal or disjoint. No ambient-dimension equality is required. -/
theorem rectangles_equal_or_disjoint (R : AddSubgroup (A×B)) {a a' : A} {b b' : B}
    (h : (a,b)∈R) (h' : (a',b')∈R) :
    (cosetClass (rowKernel R) a = cosetClass (rowKernel R) a' ∧
     cosetClass (columnKernel R) b = cosetClass (columnKernel R) b') ∨
    (Disjoint (cosetClass (rowKernel R) a) (cosetClass (rowKernel R) a') ∧
     Disjoint (cosetClass (columnKernel R) b) (cosetClass (columnKernel R) b')) := by
  have hr := cosetClass_eq_or_disjoint (rowKernel R) a a'
  have hc := cosetClass_eq_or_disjoint (columnKernel R) b b'
  have sync := classes_agree R h h'
  have ha : a∈cosetClass (rowKernel R) a := by simp [cosetClass]
  have hb : b∈cosetClass (columnKernel R) b := by simp [cosetClass]
  rcases hr with hr | hr
  · left
    refine ⟨hr,?_⟩
    have hab : a-a'∈rowKernel R := by
      change a∈cosetClass (rowKernel R) a'
      rw [← hr]
      exact ha
    have hbb : b-b'∈columnKernel R := sync.mp hab
    rcases hc with hc | hc
    · exact hc
    · exact (Set.disjoint_left.mp hc hb hbb).elim
  · right
    refine ⟨hr,?_⟩
    rcases hc with hc | hc
    · have hbb : b-b'∈columnKernel R := by
        change b∈cosetClass (columnKernel R) b'
        rw [← hc]
        exact hb
      have haa : a-a'∈rowKernel R := sync.mpr hbb
      exact (Set.disjoint_left.mp hr ha haa).elim
    · exact hc
/-- Exact union-of-rectangles description of the subgroup. -/
theorem union_rectangles (R : AddSubgroup (A×B)) (a : A) (b : B) :
    (a,b)∈R ↔ ∃ a₀ b₀, (a₀,b₀)∈R ∧
      a∈cosetClass (rowKernel R) a₀ ∧ b∈cosetClass (columnKernel R) b₀ := by
  constructor
  · intro h
    exact ⟨a,b,h,by simp [cosetClass],by simp [cosetClass]⟩
  · rintro ⟨a₀,b₀,h,ha,hb⟩
    exact full_rectangle R h ha hb
end Groups

section Counting
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Small-row and small-column rectangles together cost at most 2kn cells. -/
theorem small_rectangles_bound (I : Finset ι) (r c e : ι→ℕ) (k n : ℕ)
    (rows : ∑ i∈I,r i ≤ n) (columns : ∑ i∈I,c i ≤ n)
    (capacity : ∀ i∈I,e i ≤ r i*c i) :
    ∑ i∈I.filter (fun i => r i<k ∨ c i<k),e i ≤ 2*k*n := by
  have point (i) (hi:i∈I.filter (fun i => r i<k ∨ c i<k)) : e i ≤ k*(r i+c i) := by
    have he := capacity i (Finset.mem_filter.mp hi).1
    rcases (Finset.mem_filter.mp hi).2 with h | h
    · have hh := Nat.mul_le_mul_right (c i) (Nat.le_of_lt h)
      nlinarith
    · have hh := Nat.mul_le_mul_left (r i) (Nat.le_of_lt h)
      nlinarith
  calc (∑ i∈I.filter (fun i => r i<k ∨ c i<k),e i)
       ≤ ∑ i∈I.filter (fun i => r i<k ∨ c i<k),k*(r i+c i) := Finset.sum_le_sum point
       _ ≤ ∑ i∈I,k*(r i+c i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
       _ = k*((∑ i∈I,r i)+(∑ i∈I,c i)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
       _ ≤ 2*k*n := by nlinarith [Nat.mul_le_mul_left k rows, Nat.mul_le_mul_left k columns]

omit [DecidableEq ι] in
/-- An exact integer density certificate: if the small rectangles cannot hold
all cells, a large rectangle contains a correspondingly large share. -/
theorem dense_rectangle (I : Finset ι) (r c e : ι→ℕ) (k n : ℕ)
    (rows : ∑ i∈I,r i ≤ n) (columns : ∑ i∈I,c i ≤ n)
    (capacity : ∀ i∈I,e i ≤ r i*c i)
    (dense : 2*k*n < ∑ i∈I,e i) :
    ∃ j∈I,k≤r j ∧ k≤c j ∧
      k*(∑ i∈I,e i) ≤ 2*k^2*n+n*e j := by
  let big := I.filter (fun i => k≤r i ∧ k≤c i)
  let small := I.filter (fun i => r i<k ∨ c i<k)
  have split : (∑ i∈I,e i) = (∑ i∈small,e i)+(∑ i∈big,e i) := by
    have hs : small = I.filter (fun i => ¬(k≤r i ∧ k≤c i)) := by ext i; simp [small]; omega
    rw [hs]
    simpa only [big, Nat.add_comm] using (Finset.sum_filter_add_sum_filter_not I (fun i => k≤r i ∧ k≤c i) e).symm
  have hs : (∑ i∈small,e i) ≤ 2*k*n := small_rectangles_bound I r c e k n rows columns capacity
  have nonempty : big.Nonempty := by
    by_contra hn
    have hz : big=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [hz,Finset.sum_empty,add_zero] at split
    omega
  obtain ⟨j,hj,maximal⟩ := Finset.exists_max_image big e nonempty
  have hj' := Finset.mem_filter.mp hj
  refine ⟨j,hj'.1,hj'.2.1,hj'.2.2,?_⟩
  have count : big.card*k ≤ n := calc
    big.card*k = ∑ _i∈big,k := by simp
    _ ≤ ∑ i∈big,r i := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.1)
    _ ≤ ∑ i∈I,r i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ n := rows
  have hebig : (∑ i∈big,e i) ≤ big.card*e j := by
    calc _ ≤ ∑ _i∈big,e j := Finset.sum_le_sum (fun i hi => maximal i hi)
         _ = _ := by simp
  have hmul := Nat.mul_le_mul_left k hebig
  have hcap := Nat.mul_le_mul_right (e j) count
  have hsmall := Nat.mul_le_mul_left k hs
  have hsplit := congrArg (fun t => k*t) split
  nlinarith [hsplit]
omit [DecidableEq ι] in
/-- Disjoint finite classes contained in a finite pool have the expected
sum-of-sizes budget. -/
theorem disjoint_budget {X : Type*} [DecidableEq X] (I : Finset ι)
    (F : ι→Finset X) (pool : Finset X)
    (disjoint : (I:Set ι).PairwiseDisjoint F)
    (contained : ∀ i∈I,F i⊆pool) :
    (∑ i∈I,(F i).card) ≤ pool.card := by
  classical
  calc (∑ i∈I,(F i).card) = (I.biUnion F).card := (Finset.card_biUnion disjoint).symm
       _ ≤ pool.card := Finset.card_le_card (by
         intro x hx
         obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
         exact contained i hi hx)

omit [DecidableEq ι] in
/-- Density extraction for actual pairwise-disjoint row and column classes. -/
theorem dense_disjoint_rectangle {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (I : Finset ι) (R : ι→Finset X) (C : ι→Finset Y)
    (allRows : Finset X) (allColumns : Finset Y) (e : ι→ℕ) (k n : ℕ)
    (rowDisjoint : (I:Set ι).PairwiseDisjoint R)
    (columnDisjoint : (I:Set ι).PairwiseDisjoint C)
    (rowContained : ∀ i∈I,R i⊆allRows)
    (columnContained : ∀ i∈I,C i⊆allColumns)
    (rowSize : allRows.card ≤ n) (columnSize : allColumns.card ≤ n)
    (capacity : ∀ i∈I,e i≤(R i).card*(C i).card)
    (dense : 2*k*n < ∑ i∈I,e i) :
    ∃ j∈I,k≤(R j).card ∧ k≤(C j).card ∧
      k*(∑ i∈I,e i) ≤ 2*k^2*n+n*e j := by
  exact dense_rectangle I (fun i => (R i).card) (fun i => (C i).card) e k n
    ((disjoint_budget I R allRows rowDisjoint rowContained).trans rowSize)
    ((disjoint_budget I C allColumns columnDisjoint columnContained).trans columnSize)
    capacity dense
end Counting

#print axioms full_rectangle
#print axioms classes_agree
#print axioms rectangles_equal_or_disjoint
#print axioms small_rectangles_bound
#print axioms dense_rectangle
#print axioms union_rectangles
#print axioms disjoint_budget
#print axioms dense_disjoint_rectangle
end H2TorusRectangles
