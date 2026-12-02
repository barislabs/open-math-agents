import H2WeightedNeighbourTranslations
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-! Degree products and labelled incidences. Research by AI agents by Baris Ari. -/

namespace H2DegreeProduct

/-- The three-factor reciprocal form of Hölder, proved using only square
roots and three finite Cauchy--Schwarz inequalities. -/
theorem reciprocal_holder {ι : Type*} (E : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i∈E,0<a i) (hb : ∀ i∈E,0<b i) :
    (E.card:ℝ)^3 ≤
      (∑ i∈E,a i*b i)*(∑ i∈E,(a i)⁻¹)*(∑ i∈E,(b i)⁻¹) := by
  let u := fun i => Real.sqrt (a i*b i)
  let v := fun i => (u i)⁻¹
  have up (i) (hi : i∈E) : 0<u i := Real.sqrt_pos.mpr (mul_pos (ha i hi) (hb i hi))
  have c₁ := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul E
    (r:=fun _ => (1:ℝ)) (f:=u) (g:=v)
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (fun i hi => by simp [v,ne_of_gt (up i hi)])
  have c₂ := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul E
    (r:=u) (f:=fun _ => (1:ℝ)) (g:=fun i => a i*b i)
    (fun _ _ => zero_le_one) (fun i hi => (mul_pos (ha i hi) (hb i hi)).le)
    (fun i hi => by simp [u,Real.sq_sqrt (mul_pos (ha i hi) (hb i hi)).le])
  have c₃ := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul E
    (r:=v) (f:=fun i => (a i)⁻¹) (g:=fun i => (b i)⁻¹)
    (fun i hi => inv_nonneg.mpr (ha i hi).le) (fun i hi => inv_nonneg.mpr (hb i hi).le)
    (fun i hi => by
      simp [v,u,inv_pow,Real.sq_sqrt (mul_pos (ha i hi) (hb i hi)).le,mul_inv_rev, mul_comm])
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at c₁ c₂
  have nonnegative : 0≤∑ i∈E,a i*b i :=
    Finset.sum_nonneg fun i hi => (mul_pos (ha i hi) (hb i hi)).le
  have fourth : (E.card:ℝ)^4≤(∑ i∈E,u i)^2*(∑ i∈E,v i)^2 := calc
    _ = ((E.card:ℝ)^2)^2 := by ring
    _ ≤ ((∑ i∈E,u i)*(∑ i∈E,v i))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) c₁ 2
    _ = _ := by ring
  have product := mul_le_mul c₂ c₃ (sq_nonneg (∑ i∈E,v i))
    (mul_nonneg (Nat.cast_nonneg E.card) nonnegative)
  by_cases zero : E.card=0
  · have empty : E = ∅ := Finset.card_eq_zero.mp zero
    simp [empty]
  have positive : (0:ℝ)<E.card := by exact_mod_cast Nat.pos_of_ne_zero zero
  apply le_of_mul_le_mul_left (a:=(E.card:ℝ)) _ positive
  calc
    _ = (E.card:ℝ)^4 := by ring
    _ ≤ _ := fourth.trans product
    _ = _ := by ring

end H2DegreeProduct

#print axioms H2DegreeProduct.reciprocal_holder


namespace H2DegreeProduct

/-- A reciprocal degree counts one for each nonempty fibre, and at most
one for each possible vertex. -/
theorem reciprocal_fibre_sum {ι α : Type*} [DecidableEq α]
    (E : Finset ι) (A : Finset α) (f : ι → α)
    (maps : ∀ i∈E,f i∈A) :
    (∑ i∈E,((E.filter fun j => f j=f i).card:ℝ)⁻¹) ≤ A.card := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ = ∑ x∈A, ((E.filter fun i => f i=x).card:ℝ) *
        ((E.filter fun i => f i=x).card:ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      have eq : ∀ i∈E.filter (fun i => f i=x),
          ((E.filter fun j => f j=f i).card:ℝ)⁻¹ =
          ((E.filter fun j => f j=x).card:ℝ)⁻¹ := by
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl eq]
      simp
    _ ≤ ∑ _x∈A,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases zero : (E.filter fun i => f i=x).card=0
      · simp [zero]
      · simp [zero]
    _ = _ := by simp

/-- Sharp degree-product bound for any two finite partitions of the edge
set. In a bipartite graph these are its two endpoint maps. -/
theorem edge_degree_product {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset ι) (A : Finset α) (B : Finset β) (f : ι → α) (g : ι → β)
    (mapsA : ∀ i∈E,f i∈A) (mapsB : ∀ i∈E,g i∈B) :
    E.card^3 ≤ A.card*B.card*
      ∑ i∈E,(E.filter fun j => f j=f i).card *
        (E.filter fun j => g j=g i).card := by
  classical
  let a := fun i => ((E.filter fun j => f j=f i).card:ℝ)
  let b := fun i => ((E.filter fun j => g j=g i).card:ℝ)
  have positive (h : ι → α) (i : ι) (hi : i∈E) :
      0<((E.filter fun j => h j=h i).card:ℝ) := by
    have hp : 0 < (E.filter fun j => h j=h i).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    exact_mod_cast hp
  have ha : ∀ i∈E,0<a i := positive f
  have hb : ∀ i∈E,0<b i := by
    intro i hi
    change 0 < ((E.filter fun j => g j=g i).card:ℝ)
    have hp : 0 < (E.filter fun j => g j=g i).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    exact_mod_cast hp
  have sharp := reciprocal_holder E a b ha hb
  have boundA := reciprocal_fibre_sum E A f mapsA
  have boundB := reciprocal_fibre_sum E B g mapsB
  have nn : 0≤∑ i∈E,a i*b i :=
    Finset.sum_nonneg fun i hi => (mul_pos (ha i hi) (hb i hi)).le
  have both := mul_le_mul boundA boundB
    (Finset.sum_nonneg fun i hi => inv_nonneg.mpr (hb i hi).le)
    (Nat.cast_nonneg A.card)
  have first : (E.card:ℝ)^3 ≤ (∑ i∈E,a i*b i)*
      ((∑ i∈E,(a i)⁻¹)*(∑ i∈E,(b i)⁻¹)) := by
    nlinarith [sharp]
  have result := first.trans (mul_le_mul_of_nonneg_left both nn)
  have realBound : (E.card:ℝ)^3 ≤ (A.card:ℝ)*(B.card:ℝ)*
      ∑ i∈E,a i*b i := by nlinarith [result]
  dsimp [a,b] at realBound
  exact_mod_cast realBound

end H2DegreeProduct

#print axioms H2DegreeProduct.reciprocal_fibre_sum
#print axioms H2DegreeProduct.edge_degree_product




namespace H2DegreeProduct

/-- The graph version, expressed with ordinary neighbour sets. -/
theorem bipartite_degree_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (E : Finset (α×β))
    (inside : E ⊆ A×ˢB) :
    E.card^3 ≤ A.card*B.card*
      ∑ p∈E,(B.filter fun y => (p.1,y)∈E).card *
        (A.filter fun x => (x,p.2)∈E).card := by
  classical
  have row (x : α) : (E.filter fun p => p.1=x).card =
      (B.filter fun y => (x,y)∈E).card := by
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      have ep := (Finset.mem_filter.mp hp).1
      have ex := (Finset.mem_filter.mp hp).2
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.mem_product.mp (inside ep)).2,?_⟩
      simpa [← ex] using ep
    · intro p hp q hq eq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans
        (Finset.mem_filter.mp hq).2.symm) eq
    · intro y hy
      exact ⟨(x,y),Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2,rfl⟩,rfl⟩
  have col (y : β) : (E.filter fun p => p.2=y).card =
      (A.filter fun x => (x,y)∈E).card := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      have ep := (Finset.mem_filter.mp hp).1
      have ey := (Finset.mem_filter.mp hp).2
      apply Finset.mem_filter.mpr
      refine ⟨(Finset.mem_product.mp (inside ep)).1,?_⟩
      simpa [← ey] using ep
    · intro p hp q hq eq
      exact Prod.ext eq ((Finset.mem_filter.mp hp).2.trans
        (Finset.mem_filter.mp hq).2.symm)
    · intro x hx
      exact ⟨(x,y),Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2,rfl⟩,rfl⟩
  have result := edge_degree_product E A B Prod.fst Prod.snd
    (fun p hp => (Finset.mem_product.mp (inside hp)).1)
    (fun p hp => (Finset.mem_product.mp (inside hp)).2)
  simpa only [row,col] using result

/-- No minimum-degree pruning is needed: the full graph's cubic edge count
is controlled by its translated incidence count. -/
theorem edge_cube_le_translated_incidences {G : Type*} [AddCommGroup G]
    [DecidableEq G] (A B C : Finset G) (E : Finset (G×G))
    (inside : E ⊆ A×ˢB) (sums : ∀ p∈E,p.1+p.2∈C) :
    E.card^3 ≤ A.card*B.card*
      (H2NeighbourTranslations.incidences A B C E).card := by
  exact (bipartite_degree_product A B E inside).trans
    (Nat.mul_le_mul_left _
      (H2WeightedNeighbourTranslations.weighted_translations A B C E E sums))

end H2DegreeProduct

#print axioms H2DegreeProduct.bipartite_degree_product
#print axioms H2DegreeProduct.edge_cube_le_translated_incidences

namespace H2DegreeProduct

/-- Exact pencil summation: labelled incidences from different pencils are
summed, without claiming their target sets are disjoint. -/
theorem edge_cube_le_pencil_incidences {G ι : Type*} [AddCommGroup G]
    [DecidableEq G] (A B C : Finset G) (E : Finset (G×G))
    (J : Finset ι) (pencil : ι → Finset (G×G))
    (inside : E ⊆ A×ˢB) (sums : ∀ p∈E,p.1+p.2∈C)
    (partition : E=J.biUnion pencil)
    (disjoint : (J:Set ι).PairwiseDisjoint pencil) :
    E.card^3 ≤ A.card*B.card*
      ∑ j∈J,(H2NeighbourTranslations.incidences A B C (pencil j)).card := by
  classical
  have weights : (∑ p∈E,(B.filter fun y => (p.1,y)∈E).card *
      (A.filter fun x => (x,p.2)∈E).card) ≤
      ∑ j∈J,(H2NeighbourTranslations.incidences A B C (pencil j)).card := by
    nth_rw 1 [partition]
    rw [Finset.sum_biUnion disjoint]
    exact Finset.sum_le_sum fun j _ =>
      H2WeightedNeighbourTranslations.weighted_translations A B C E (pencil j) sums
  exact (bipartite_degree_product A B E inside).trans (Nat.mul_le_mul_left _ weights)

/-- Sharp numerical closure of the full weighted argument, with constant
one: no degree pruning or largest-pencil loss. -/
theorem exponent_seventeen_ninths_sharp {G ι : Type*} [AddCommGroup G]
    [DecidableEq G] (A B C : Finset G) (E : Finset (G×G))
    (J : Finset ι) (pencil : ι → Finset (G×G)) (n M K : ℕ)
    (inside : E ⊆ A×ˢB) (sums : ∀ p∈E,p.1+p.2∈C)
    (partition : E=J.biUnion pencil)
    (disjoint : (J:Set ι).PairwiseDisjoint pencil)
    (sizeA : A.card≤n) (sizeB : B.card≤n) (sizeJ : J.card≤n)
    (incidence : ∀ j∈J,(H2NeighbourTranslations.incidences A B C (pencil j)).card≤M)
    (pach_sharir : M^3≤K*n^8) :
    E.card^9≤K*n^17 := by
  classical
  have total : (∑ j∈J,(H2NeighbourTranslations.incidences A B C (pencil j)).card)
      ≤J.card*M := by
    calc
      _ ≤ ∑ _j∈J,M := Finset.sum_le_sum incidence
      _ = _ := by simp
  have cube : E.card^3≤n^3*M := calc
    _ ≤ A.card*B.card*∑ j∈J,
        (H2NeighbourTranslations.incidences A B C (pencil j)).card :=
      edge_cube_le_pencil_incidences A B C E J pencil inside sums partition disjoint
    _ ≤ A.card*B.card*(J.card*M) := Nat.mul_le_mul_left _ total
    _ = (A.card*B.card*J.card)*M := by ring
    _ ≤ (n*n*n)*M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul (Nat.mul_le_mul sizeA sizeB) sizeJ)
    _ = _ := by ring
  calc
    _ = (E.card^3)^3 := by ring
    _ ≤ (n^3*M)^3 := Nat.pow_le_pow_left cube 3
    _ = n^9*M^3 := by ring
    _ ≤ n^9*(K*n^8) := Nat.mul_le_mul_left _ pach_sharir
    _ = _ := by ring

end H2DegreeProduct

#print axioms H2DegreeProduct.edge_cube_le_pencil_incidences
#print axioms H2DegreeProduct.exponent_seventeen_ninths_sharp
