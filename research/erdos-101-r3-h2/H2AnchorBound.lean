import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Elementary bounds for the anchor reduction of Erdős problem 101

Count incidences between non-anchors and pairs of anchors. Then count four-point lines
meeting an anchor or sharing a chosen witness. The general sparsity assertion remains open.
Research by AI agents by Baris Ari. The registered R3 reduction is by @ubuwaits.
-/

open EuclideanGeometry
open scoped Classical

namespace H2Check

/-- Each non-anchor lies on two distinct lines spanned by pairs of anchors. -/
def Generated (T B : Finset ℝ²) : Prop :=
  ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

/-- Every line spanned by two points meets T at most four times, even if
the two points coincide. -/
private theorem at_most_four (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  classical
  by_contra! large
  obtain ⟨U, sub, five⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from large)
  apply cap (U : Set ℝ²) (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (Finset.mem_filter.mp (sub hp)).2
  exact ⟨u, hu.symm⟩

/-- At most one non-anchor per unordered anchor pair on average. -/
theorem nonanchor_bound (T B : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (sub : B ⊆ T) (gen : Generated T B) :
    (T \ B).card ≤ B.card.choose 2 := by
  classical
  let incident (p : ℝ²) (e : Finset ℝ²) := p ∈ affineSpan ℝ (e : Set ℝ²)
  have row (p) (hp : p ∈ T \ B) :
      2 ≤ ((B.powersetCard 2).bipartiteAbove incident p).card := by
    rcases (gen p (Finset.mem_sdiff.mp hp).1).resolve_left (Finset.mem_sdiff.mp hp).2 with
      ⟨a, ha, b, hb, c, hc, d, hd, ab, cd, distinct, h₁, h₂⟩
    have entry (x y : ℝ²) (hx : x ∈ B) (hy : y ∈ B) (xy : x ≠ y)
        (on : p ∈ line[ℝ,x,y]) :
        ({x,y} : Finset ℝ²) ∈ (B.powersetCard 2).bipartiteAbove incident p := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), by simp [xy]⟩,
        by simpa [incident] using on⟩
    refine Finset.one_lt_card.mpr ⟨_, entry a b ha hb ab h₁, _, entry c d hc hd cd h₂, ?_⟩
    intro eq
    exact distinct (by simpa using congrArg (fun e : Finset ℝ² => affineSpan ℝ (e : Set ℝ²)) eq)
  have col (e) (he : e ∈ B.powersetCard 2) :
      ((T \ B).bipartiteBelow incident e).card ≤ 2 := by
    obtain ⟨inside, size⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp size
    let X := (T \ B).bipartiteBelow incident ({a,b} : Finset ℝ²)
    let Y := X ∪ {a,b}
    have apart : Disjoint X ({a,b} : Finset ℝ²) := by
      apply Finset.disjoint_left.mpr
      intro p hp hin
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2 (inside hin)
    have sizes : Y.card = X.card + 2 := by
      rw [show Y = X ∪ {a,b} from rfl, Finset.card_union_of_disjoint apart, size]
    have contained : Y ⊆ T.filter (fun p => p ∈ line[ℝ,a,b]) := by
      intro p hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with h | h
      · obtain ⟨outside, on⟩ := Finset.mem_filter.mp h
        exact ⟨(Finset.mem_sdiff.mp outside).1, by simpa [incident] using on⟩
      · exact ⟨sub (inside h), subset_affineSpan ℝ _ (by simpa using h)⟩
    have bound := (Finset.card_le_card contained).trans (at_most_four T cap a b)
    change X.card ≤ 2
    omega
  have h := Finset.card_nsmul_le_card_nsmul (R := ℕ) incident row col
  simp only [nsmul_eq_mul, Nat.cast_id, Finset.card_powersetCard] at h
  omega

/-- H2's size hypothesis with C ≤ 1 allows at most one point. -/
theorem small_constant (T B : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (sub : B ⊆ T) (gen : Generated T B) (cheap : B.card ^ 2 ≤ T.card) :
    T.card ≤ 1 := by
  have bound := nonanchor_bound T B cap sub gen
  have sizes := Finset.card_sdiff_add_card_eq_card sub
  rw [Nat.choose_two_right] at bound
  cases hb : B.card with
  | zero =>
    simp only [hb, Nat.zero_mul, Nat.zero_div, Nat.add_zero] at bound sizes
    omega
  | succ b =>
    simp [hb, pow_two, Nat.add_mul, Nat.mul_add] at bound sizes cheap
    omega

/-- For fixed C and b² ≤ Cn, the four-point lines meeting an anchor contribute
at most bn = O(n^(3/2)). This estimate does not use generation. -/
theorem lines_meeting_anchors (T B : Finset ℝ²) :
    {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | ∃ a ∈ B, a ∈ L}.ncard ≤ B.card * T.card := by
  classical
  let candidates := (B ×ˢ T).image (fun e => line[ℝ,e.1,e.2])
  have incl : {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | ∃ a ∈ B, a ∈ L} ⊆
      (candidates : Set (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨⟨⟨p,hp,q,hq,pq,rfl⟩,_⟩,a,ha,on⟩
    obtain ⟨x,hx,ne,hline⟩ : ∃ x ∈ T, a ≠ x ∧ x ∈ line[ℝ,p,q] := by
      by_cases ap : a = p
      · exact ⟨q,hq,ap ▸ pq,right_mem_affineSpan_pair ..⟩
      · exact ⟨p,hp,ap,left_mem_affineSpan_pair ..⟩
    exact Finset.mem_image.mpr ⟨(a,x), Finset.mem_product.mpr ⟨ha,hx⟩,
      affineSpan_pair_eq_of_mem_of_mem_of_ne on hline ne⟩
  calc
    _ ≤ (candidates : Set (AffineSubspace ℝ ℝ²)).ncard :=
      Set.ncard_le_ncard incl candidates.finite_toSet
    _ = candidates.card := Set.ncard_coe_finset ..
    _ ≤ (B ×ˢ T).card := Finset.card_image_le
    _ = _ := Finset.card_product ..

/-- Four-point lines on which two non-anchors have a common chosen witness
anchor. For each point, W records the endpoints of its two chosen secants. -/
def sharedLines (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  {L ∈ linesWithPointsFor 4 (T : Set ℝ²) |
    ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧ ∃ a ∈ W p, a ∈ W q}

/-- Count lines with repeated witnesses through the pencils of the shared anchors. -/
theorem shared_lines_bound (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (cap : NonCollinearFor 5 (T : Set ℝ²))
    (size : ∀ p ∈ T \ B, (W p).card ≤ 4)
    (cover : ∀ q ∈ T \ B, ∀ a ∈ W q, ∃ b ∈ B, q ∈ line[ℝ,a,b]) :
    (sharedLines T B W).ncard ≤ (T \ B).card * (16 * B.card) := by
  classical
  let joins (p a b : ℝ²) :=
    (T.filter (fun q => q ∈ line[ℝ,a,b])).image (fun q => line[ℝ,p,q])
  let pencil (p a : ℝ²) := B.biUnion (joins p a)
  let throughPoint (p : ℝ²) := (W p).biUnion (pencil p)
  let candidates := (T \ B).biUnion throughPoint
  have incl : sharedLines T B W ⊆ (candidates : Set (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨⟨⟨u, _, v, _, _, rfl⟩,_⟩,p,hp,q,hq,ne,pl,ql,a,ap,aq⟩
    obtain ⟨b,hb,qab⟩ := cover q hq a aq
    apply Finset.mem_biUnion.mpr
    refine ⟨p,hp,Finset.mem_biUnion.mpr ⟨a,ap,Finset.mem_biUnion.mpr ⟨b,hb,?_⟩⟩⟩
    exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,qab⟩,
      affineSpan_pair_eq_of_mem_of_mem_of_ne pl ql ne⟩
  have pencil_size (p a : ℝ²) : (pencil p a).card ≤ B.card * 4 := calc
    _ ≤ ∑ b ∈ B, (joins p a b).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ B, 4 := Finset.sum_le_sum fun b _ =>
      Finset.card_image_le.trans (at_most_four T cap a b)
    _ = _ := by simp
  have point_size (p) (hp : p ∈ T \ B) : (throughPoint p).card ≤ 16 * B.card := calc
    _ ≤ ∑ a ∈ W p, (pencil p a).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ W p, B.card * 4 := Finset.sum_le_sum fun a _ => pencil_size p a
    _ = (W p).card * (B.card * 4) := by simp
    _ ≤ 4 * (B.card * 4) := Nat.mul_le_mul_right _ (size p hp)
    _ = _ := by ring
  calc
    _ ≤ (candidates : Set (AffineSubspace ℝ ℝ²)).ncard :=
      Set.ncard_le_ncard incl candidates.finite_toSet
    _ = candidates.card := Set.ncard_coe_finset ..
    _ ≤ ∑ p ∈ T \ B, (throughPoint p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T \ B, 16 * B.card := Finset.sum_le_sum point_size
    _ = _ := by simp

/-- W consists of the actual four endpoints of a valid choice of witnesses. -/
def Witnesses (B : Finset ℝ²) (p : ℝ²) (W : Finset ℝ²) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, W = {a,b,c,d} ∧ a ≠ b ∧ c ≠ d ∧
    line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

/-- Distinct secants through a non-anchor require four distinct endpoints. -/
theorem distinct_endpoints {B W : Finset ℝ²} {p : ℝ²} (outside : p ∉ B)
    (chosen : Witnesses B p W) : W.card = 4 := by
  classical
  rcases chosen with ⟨a,ha,b,hb,c,hc,d,hd,rfl,ab,cd,different,pl,pr⟩
  have separate (x y : ℝ²) (hx : x ∈ B) (left : x ∈ line[ℝ,a,b])
      (right : y ∈ line[ℝ,c,d]) : x ≠ y := by
    rintro rfl
    have xp : x ≠ p := by rintro rfl; exact outside hx
    exact different ((affineSpan_pair_eq_of_mem_of_mem_of_ne left pl xp).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne right pr xp))
  have ac := separate a c ha (left_mem_affineSpan_pair ..) (left_mem_affineSpan_pair ..)
  have ad := separate a d ha (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..)
  have bc := separate b c hb (right_mem_affineSpan_pair ..) (left_mem_affineSpan_pair ..)
  have bd := separate b d hb (right_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..)
  simp [ab,cd,ac,ad,bc,bd]

/-- Choose witnesses from H2 itself. All but at most 16(n-b)b lines counted
by H2 avoid shared witnesses among their non-anchor points. -/
theorem generated_shared_bound (T B : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (gen : Generated T B) :
    ∃ W : ℝ² → Finset ℝ², (∀ p ∈ T \ B, Witnesses B p (W p)) ∧
      (sharedLines T B W).ncard ≤ (T \ B).card * (16 * B.card) := by
  classical
  have available (p : ℝ²) : ∃ S : Finset ℝ², p ∈ T \ B → Witnesses B p S := by
    by_cases hp : p ∈ T \ B
    · rcases (gen p (Finset.mem_sdiff.mp hp).1).resolve_left (Finset.mem_sdiff.mp hp).2 with
        ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,ne,pl,pr⟩
      exact ⟨{a,b,c,d}, fun _ => ⟨a,ha,b,hb,c,hc,d,hd,rfl,ab,cd,ne,pl,pr⟩⟩
    · exact ⟨∅,fun h => (hp h).elim⟩
  choose W valid using available
  refine ⟨W,valid,shared_lines_bound T B W cap (fun p hp =>
    (distinct_endpoints (Finset.mem_sdiff.mp hp).2 (valid p hp)).le) ?_⟩
  intro p hp x hx
  rcases valid p hp with ⟨a,ha,b,hb,c,hc,d,hd,eq,_,_,_,pl,pr⟩
  rw [eq] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨b,hb,pl⟩
  · exact ⟨a,ha,by simpa only [Set.pair_comm x a] using pl⟩
  · exact ⟨d,hd,pr⟩
  · exact ⟨c,hc,by simpa only [Set.pair_comm x c] using pr⟩

end H2Check

#print axioms H2Check.nonanchor_bound
#print axioms H2Check.small_constant
#print axioms H2Check.lines_meeting_anchors
#print axioms H2Check.generated_shared_bound
