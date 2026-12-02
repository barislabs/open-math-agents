import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Tactic

/-! Glue real point sets by a translation avoiding mixed triples. Research by AI agents by Baris Ari. -/

open EuclideanGeometry
open scoped Classical

namespace H2Translate

private theorem fresh (S : Set ℝ²) (finite : S.Finite) :
    ∃ p : ℝ², p ∉ S ∧ ∀ u ∈ S, ∀ v ∈ S, p ∉ line[ℝ,u,v] := by
  obtain ⟨x,hx⟩ := (finite.image (fun p : ℝ² => p 0)).exists_notMem
  let atX (uv : ℝ² × ℝ²) := uv.1 1 + (x-uv.1 0)/(uv.2 0-uv.1 0)*(uv.2 1-uv.1 1)
  obtain ⟨y,hy⟩ := ((finite.prod finite).image atX).exists_notMem
  let p : ℝ² := WithLp.toLp 2 ![x,y]
  have p0 : p 0 = x := rfl
  have p1 : p 1 = y := rfl
  refine ⟨p,fun hp => hx ⟨p,hp,p0⟩,?_⟩
  intro u hu v hv hit
  obtain ⟨a,ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hit
  rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] at ha
  have h0 : a*(v 0-u 0)+u 0=x := p0 ▸ congrArg (fun p : ℝ² => p 0) ha
  have h1 : a*(v 1-u 1)+u 1=y := p1 ▸ congrArg (fun p : ℝ² => p 1) ha
  have ne : v 0-u 0 ≠ 0 := by
    intro eq
    apply hx
    exact ⟨u,hu,by simpa [eq] using h0⟩
  have alpha : a=(x-u 0)/(v 0-u 0) := (eq_div_iff ne).mpr (by linarith only [h0])
  apply hy
  refine ⟨(u,v),⟨hu,hv⟩,?_⟩
  change u 1+(x-u 0)/(v 0-u 0)*(v 1-u 1)=y
  rw [← alpha,add_comm,h1]

/-- A translate can avoid every mixed triple, simultaneously for both ways
of choosing which component supplies two of the three points. -/
theorem exists_translate (S U : Finset ℝ²) : ∃ t : ℝ²,
    (∀ p ∈ S, ∀ q ∈ U, t+q ≠ p) ∧
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ U, t+r ∉ line[ℝ,p,q]) ∧
    (∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ S, r ∉ line[ℝ,t+p,t+q]) := by
  classical
  let F := (S ×ˢ U).image (fun z => z.1-z.2)
  obtain ⟨t,away,avoid⟩ := fresh (F : Set ℝ²) F.finite_toSet
  have member (p) (hp : p ∈ S) (q) (hq : q ∈ U) : p-q ∈ (F : Set ℝ²) :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩
  refine ⟨t,?_,?_,?_⟩
  · intro p hp q hq eq
    exact away ((eq_sub_iff_add_eq.mpr eq) ▸ member p hp q hq)
  · intro p hp q hq r hr hit
    apply avoid (p-r) (member p hp r hr) (q-r) (member q hq r hr)
    obtain ⟨a,ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hit
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨a,?_⟩
    rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] at ha ⊢
    rw [show q-r-(p-r)=q-p by abel]
    calc
      a • (q-p)+(p-r) = (a • (q-p)+p)-r := by abel
      _ = t := by rw [ha]; abel
  · intro p hp q hq r hr hit
    apply avoid (r-p) (member r hr p hp) (r-q) (member r hr q hq)
    obtain ⟨a,ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hit
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨a,?_⟩
    rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] at ha ⊢
    rw [show t+q-(t+p)=q-p by abel] at ha
    rw [show r-q-(r-p)=-(q-p) by abel,smul_neg]
    rw [← ha]
    abel

/-- The first avoidance condition preserves exact four-point lines, including
their exact multiplicity, when the translated component is added. -/
theorem retained_lines (S U : Finset ℝ²) (t : ℝ²)
    (avoid : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ U, t+r ∉ line[ℝ,p,q]) :
    linesWithPointsFor 4 (S : Set ℝ²) ⊆
      linesWithPointsFor 4 ((S ∪ U.image (t+·) : Finset ℝ²) : Set ℝ²) := by
  classical
  rintro L ⟨⟨p,hp,q,hq,ne,rfl⟩,count⟩
  refine ⟨⟨p,Finset.mem_union_left _ hp,q,Finset.mem_union_left _ hq,ne,rfl⟩,?_⟩
  have eq : (line[ℝ,p,q] : Set ℝ²) ∩ ((S ∪ U.image (t+·) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ,p,q] : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    constructor
    · rintro ⟨on,inside⟩
      rcases Finset.mem_union.mp inside with h | h
      · exact ⟨on,h⟩
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact (avoid p hp q hq r hr on).elim
    · rintro ⟨on,inside⟩
      exact ⟨on,Finset.mem_union_left _ inside⟩
  rw [eq]
  exact count

theorem retained_count (S U : Finset ℝ²) (t : ℝ²)
    (avoid : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ U, t+r ∉ line[ℝ,p,q]) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((S ∪ U.image (t+·) : Finset ℝ²) : Set ℝ²)).ncard := by
  let V := S ∪ U.image (t+·)
  have finite : (linesWithPointsFor 4 (V : Set ℝ²)).Finite := by
    apply (V.finite_toSet.image2 (fun p q => line[ℝ,p,q]) V.finite_toSet).subset
    rintro L ⟨⟨p,hp,q,hq,_,eq⟩,_⟩
    exact ⟨p,hp,q,hq,eq⟩
  exact Set.ncard_le_ncard (retained_lines S U t avoid) finite

/-- Mixed-triple avoidance alone forces every collinear set of size at least
three in the union to lie entirely in one component. -/
theorem one_component (S V W : Finset ℝ²)
    (sub : W ⊆ S ∪ V) (large : 3 ≤ W.card) (col : Collinear ℝ (W : Set ℝ²))
    (left : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ V, r ∉ line[ℝ,p,q])
    (right : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ r ∈ S, r ∉ line[ℝ,p,q]) :
    W ⊆ S ∨ W ⊆ V := by
  classical
  have inside {A B : Finset ℝ²} (cover : W ⊆ A ∪ B)
      (avoid : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ r ∈ B, r ∉ line[ℝ,p,q])
      (many : 1 < (W.filter (· ∈ A)).card) : W ⊆ A := by
    obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp many
    obtain ⟨pw,ps⟩ := Finset.mem_filter.mp hp
    obtain ⟨qw,qs⟩ := Finset.mem_filter.mp hq
    intro r rw
    rcases Finset.mem_union.mp (cover rw) with rs | rv
    · exact rs
    · exact (avoid p ps q qs ne r rv (col.mem_affineSpan_of_mem_of_ne pw qw rw ne)).elim
  by_cases many : 1 < (W.filter (· ∈ S)).card
  · exact Or.inl (inside sub left many)
  · have cover : W ⊆ W.filter (· ∈ S) ∪ W.filter (· ∈ V) := by
      intro p hp
      simpa [hp] using sub hp
    have bound := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
    exact Or.inr (inside (by simpa [Finset.union_comm] using sub) right (by omega))

theorem cap_union (S V : Finset ℝ²)
    (scap : NonCollinearFor 5 (S : Set ℝ²)) (vcap : NonCollinearFor 5 (V : Set ℝ²))
    (left : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∀ r ∈ V, r ∉ line[ℝ,p,q])
    (right : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ r ∈ S, r ∉ line[ℝ,p,q]) :
    NonCollinearFor 5 ((S ∪ V : Finset ℝ²) : Set ℝ²) := by
  intro A sub finite card col
  let W := finite.toFinset
  have wc : W.card = 5 := by simpa [W,Set.ncard_eq_toFinset_card A finite] using card
  have wsub : W ⊆ S ∪ V := fun p hp => sub (finite.mem_toFinset.mp hp)
  have wcol : Collinear ℝ (W : Set ℝ²) := by simpa [W,finite.coe_toFinset] using col
  rcases one_component S V W wsub (by omega) wcol left right with h | h
  · exact scap (W : Set ℝ²) (Finset.coe_subset.mpr h) W.finite_toSet (by simpa using wc) wcol
  · exact vcap (W : Set ℝ²) (Finset.coe_subset.mpr h) W.finite_toSet (by simpa using wc) wcol

theorem cap_translate (U : Finset ℝ²) (t : ℝ²)
    (cap : NonCollinearFor 5 (U : Set ℝ²)) :
    NonCollinearFor 5 ((U.image (t+·) : Finset ℝ²) : Set ℝ²) := by
  classical
  intro A sub finite card col
  let W := finite.toFinset
  let Z := W.image (fun x => x-t)
  have zsub : Z ⊆ U := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp (sub (finite.mem_toFinset.mp hx))
    simpa [← eq] using hu
  have zsize : Z.card = 5 := by
    rw [show Z = W.image (fun x => x-t) from rfl,
      Finset.card_image_of_injective _ (fun x y h => by
        have hh := congrArg (fun z => z+t) h
        simpa only [sub_add_cancel] using hh)]
    simpa [W,Set.ncard_eq_toFinset_card A finite] using card
  have zcol : Collinear ℝ (Z : Set ℝ²) := by
    obtain ⟨p,v,rep⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨p-t,v,?_⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨r,eq⟩ := rep x (finite.mem_toFinset.mp hx)
    refine ⟨r,?_⟩
    rw [eq,vadd_eq_add,vadd_eq_add]
    abel
  exact cap (Z : Set ℝ²) (Finset.coe_subset.mpr zsub) Z.finite_toSet (by simpa using zsize) zcol

theorem glue (S U : Finset ℝ²) (scap : NonCollinearFor 5 (S : Set ℝ²))
    (ucap : NonCollinearFor 5 (U : Set ℝ²)) : ∃ t : ℝ²,
    Disjoint S (U.image (t+·)) ∧
    NonCollinearFor 5 ((S ∪ U.image (t+·) : Finset ℝ²) : Set ℝ²) ∧
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((S ∪ U.image (t+·) : Finset ℝ²) : Set ℝ²)).ncard := by
  classical
  obtain ⟨t,apart,left,right⟩ := exists_translate S U
  refine ⟨t,Finset.disjoint_left.mpr ?_,?_,retained_count S U t left⟩
  · intro p hp hin
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hin
    exact apart p hp q hq eq
  · apply cap_union S (U.image (t+·)) scap (cap_translate U t ucap)
    · intro p hp q hq _ r hr
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
      exact left p hp q hq x hx
    · intro p hp q hq _ r hr
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
      exact right x hx y hy r hr

end H2Translate

#print axioms H2Translate.exists_translate
#print axioms H2Translate.retained_lines
#print axioms H2Translate.retained_count
#print axioms H2Translate.cap_union
#print axioms H2Translate.glue
