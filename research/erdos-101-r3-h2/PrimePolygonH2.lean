import H2AnchorBound
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The anchor reduction for separated prime-polygon anchors

A determinant test excludes collinear intersections with disjoint witness endpoints.
Counting the remaining lines proves the finite bound and the H2 inequalities for this family.
Research by AI agents by Baris Ari for the R3 reduction by @ubuwaits.
-/

open EuclideanGeometry
open scoped Classical

namespace H2IndependentWitness

open EuclideanGeometry H2Check
open scoped Classical

def IndependentTriples (T E : Finset ℝ²) (W : ℝ² → Finset ℝ²) : Prop :=
  ∀ p ∈ T \ E, ∀ q ∈ T \ E, ∀ r ∈ T \ E,
    p≠q → p≠r → q≠r → Disjoint (W p) (W q) →
    Disjoint (W p) (W r) → Disjoint (W q) (W r) →
    ¬ Collinear ℝ ({p,q,r} : Set ℝ²)

theorem finite_four (T : Finset ℝ²) : (linesWithPointsFor 4 (T:Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ,p,q]) T.finite_toSet).subset
  rintro L ⟨⟨p,hp,q,hq,_,eq⟩,_⟩
  exact ⟨p,hp,q,hq,eq⟩

theorem covered (T B E : Finset ℝ²) (W : ℝ² → Finset ℝ²) (be : B⊆E)
    (independent : IndependentTriples T E W) :
    linesWithPointsFor 4 (T:Set ℝ²) ⊆
      {L ∈ linesWithPointsFor 4 (T:Set ℝ²) | ∃ a∈E,a∈L} ∪ sharedLines T B W := by
  classical
  intro L hL
  by_cases meet : ∃ a∈E,a∈L
  · exact Or.inl ⟨hL,meet⟩
  by_cases shared : L∈sharedLines T B W
  · exact Or.inr shared
  exfalso
  have count : (T.filter (fun p => p∈L)).card=4 := by
    have eq : ((T.filter (fun p => p∈L):Finset ℝ²):Set ℝ²)=(L:Set ℝ²)∩T := by
      ext p
      simp [and_comm]
    rw [← Set.ncard_coe_finset,eq]
    exact hL.2
  obtain ⟨U,sub,three⟩ := Finset.exists_subset_card_eq
    (show 3≤(T.filter (fun p => p∈L)).card by omega)
  obtain ⟨p,q,r,pq,pr,qr,eq⟩ := Finset.card_eq_three.mp three
  have on (x) (hx : x∈U) : x∈T ∧ x∈L := Finset.mem_filter.mp (sub hx)
  have outside (x) (hx : x∈U) : x∈T\E := by
    refine Finset.mem_sdiff.mpr ⟨(on x hx).1,?_⟩
    intro xe
    exact meet ⟨x,xe,(on x hx).2⟩
  have disjoint (x) (hx : x∈U) (y) (hy : y∈U) (ne : x≠y) : Disjoint (W x) (W y) := by
    apply Finset.disjoint_left.mpr
    intro a ax ay
    apply shared
    refine ⟨hL,x,?_,y,?_,ne,(on x hx).2,(on y hy).2,a,ax,ay⟩
    · exact Finset.mem_sdiff.mpr ⟨(on x hx).1,fun xb => (Finset.mem_sdiff.mp (outside x hx)).2 (be xb)⟩
    · exact Finset.mem_sdiff.mpr ⟨(on y hy).1,fun yb => (Finset.mem_sdiff.mp (outside y hy)).2 (be yb)⟩
  have pp : p∈U := by simp [eq]
  have qq : q∈U := by simp [eq]
  have rr : r∈U := by simp [eq]
  apply independent p (outside p pp) q (outside q qq) r (outside r rr) pq pr qr
    (disjoint p pp q qq pq) (disjoint p pp r rr pr) (disjoint q qq r rr qr)
  rcases hL.1 with ⟨a,_,b,_,_,rfl⟩
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b-ᵥa,?_⟩
  intro x hx
  have xu : x∈U := by simpa [eq] using hx
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (on x xu).2
  exact ⟨t,ht.symm⟩

theorem finite_bound (T B E : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (cap : NonCollinearFor 5 (T:Set ℝ²)) (be : B⊆E)
    (valid : ∀ p∈T\B,Witnesses B p (W p)) (independent : IndependentTriples T E W) :
    (linesWithPointsFor 4 (T:Set ℝ²)).ncard ≤ (E.card+16*B.card)*T.card := by
  classical
  have shared := shared_lines_bound T B W cap (fun p hp =>
    (distinct_endpoints (Finset.mem_sdiff.mp hp).2 (valid p hp)).le) (by
      intro p hp x hx
      rcases valid p hp with ⟨a,ha,b,hb,c,hc,d,hd,eq,_,_,_,pl,pr⟩
      rw [eq] at hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨b,hb,pl⟩
      · exact ⟨a,ha,by simpa only [Set.pair_comm x a] using pl⟩
      · exact ⟨d,hd,pr⟩
      · exact ⟨c,hc,by simpa only [Set.pair_comm x c] using pr⟩)
  have union_finite :
      ({L ∈ linesWithPointsFor 4 (T:Set ℝ²) | ∃ a∈E,a∈L} ∪ sharedLines T B W).Finite :=
    (finite_four T).subset (by
      intro L hL
      rcases hL with h | h
      · exact h.1
      · exact h.1)
  have total := (Set.ncard_le_ncard (covered T B E W be independent) union_finite).trans
    (Set.ncard_union_le _ _)
  have marked := lines_meeting_anchors T E
  have diff : (T\B).card≤T.card := Finset.card_le_card Finset.sdiff_subset
  nlinarith only [total,marked,shared,Nat.mul_le_mul_right (16*B.card) diff]

theorem sparse (C k s : ℕ) :
    ∃ N : ℕ, ∀ T B E : Finset ℝ², ∀ W : ℝ² → Finset ℝ²,
      N≤T.card → NonCollinearFor 5 (T:Set ℝ²) → B⊆E →
      E.card≤k*B.card → B.card^2≤C*T.card →
      (∀ p∈T\B,Witnesses B p (W p)) → IndependentTriples T E W →
      s*(linesWithPointsFor 4 (T:Set ℝ²)).ncard<T.card^2 := by
  refine ⟨(s*(k+16))^2*C+1,?_⟩
  intro T B E W large cap be small cheap valid independent
  have bound := finite_bound T B E W cap be valid independent
  have lc : (linesWithPointsFor 4 (T:Set ℝ²)).ncard≤((k+16)*B.card)*T.card := by
    nlinarith only [bound,Nat.mul_le_mul_right T.card small]
  have npos : 0<T.card := by omega
  have square : (s*(k+16)*B.card)^2<T.card^2 := calc
    _ = (s*(k+16))^2*B.card^2 := by ring
    _ ≤ (s*(k+16))^2*(C*T.card) := Nat.mul_le_mul_left _ cheap
    _ = ((s*(k+16))^2*C)*T.card := by ring
    _ < T.card*T.card := Nat.mul_lt_mul_of_pos_right (by omega) npos
    _ = _ := by ring
  have factor : s*(k+16)*B.card<T.card := by
    by_contra! bad
    have h:=Nat.pow_le_pow_left bad 2
    omega
  calc
    _ ≤ s*(((k+16)*B.card)*T.card) := Nat.mul_le_mul_left _ lc
    _ = (s*(k+16)*B.card)*T.card := by ring
    _ < T.card*T.card := Nat.mul_lt_mul_of_pos_right factor npos
    _ = _ := by ring

theorem generated_sparse (C k s : ℕ) :
    ∃ N : ℕ, ∀ T B : Finset ℝ²,
      N≤T.card → NonCollinearFor 5 (T:Set ℝ²) → B.card^2≤C*T.card → Generated T B →
      (∃ E : Finset ℝ², B⊆E ∧ E.card≤k*B.card ∧
        ∀ W : ℝ² → Finset ℝ², (∀ p∈T\B,Witnesses B p (W p)) → IndependentTriples T E W) →
      s*(linesWithPointsFor 4 (T:Set ℝ²)).ncard<T.card^2 := by
  obtain ⟨N,gap⟩ := sparse C k s
  refine ⟨N,?_⟩
  intro T B large cap cheap generated exceptional
  obtain ⟨E,be,small,independent⟩ := exceptional
  obtain ⟨W,valid,_⟩ := generated_shared_bound T B cap generated
  exact gap T B E W large cap be small cheap valid (independent W valid)

end H2IndependentWitness

/-! Two ingredients for testing intersections of chords of a regular polygon.
The group of prime order enters only in the last two statements. -/

namespace H2Chords

section Chord

variable {K : Type*} [CommRing K]

def xNumerator (a b c d : K) := c*d*(a+b) - a*b*(c+d)
def yNumerator (a b c d : K) := c+d-a-b
def denominator (a b c d : K) := c*d-a*b

theorem chord_intersection (a b c d : K) :
    xNumerator a b c d + a*b*yNumerator a b c d = (a+b)*denominator a b c d ∧
    xNumerator a b c d + c*d*yNumerator a b c d = (c+d)*denominator a b c d := by
  constructor <;> unfold xNumerator yNumerator denominator <;> ring

theorem rotated_intersection (a b c d t : K) :
    xNumerator (t*a) (t*b) (t*c) (t*d) = t^3*xNumerator a b c d ∧
    yNumerator (t*a) (t*b) (t*c) (t*d) = t*yNumerator a b c d ∧
    denominator (t*a) (t*b) (t*c) (t*d) = t^2*denominator a b c d := by
  refine ⟨?_,?_,?_⟩ <;> simp only [xNumerator, yNumerator, denominator] <;> ring

end Chord

section Residues

variable {p : ℕ} {ζ : ℂ}

/-- A balanced signed sum of prime-order roots can vanish only when each
residue separately has zero net coefficient. -/
theorem balanced (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p)
    (coeff : Fin p → ℤ) (total : ∑ i, coeff i = 0)
    (vanish : ∑ i, (coeff i : ℂ)*ζ^i.val = 0) : ∀ i, coeff i = 0 := by
  have equal := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int prime primitive coeff).mp vanish
  intro i
  have h : ∑ j : Fin p, coeff j = ∑ _j : Fin p, coeff i :=
    Finset.sum_congr rfl fun j _ => equal j i
  rw [total] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have nonzero : (p : ℤ) ≠ 0 := by exact_mod_cast prime.ne_zero
  exact (mul_eq_zero.mp h.symm).resolve_left nonzero

/-- The determinant has as many positive as negative terms. This form
allows different terms to have coincident exponent residues. -/
theorem residue_counts (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p)
    (pos neg : Fin p → ℕ) (size : ∑ i, pos i = ∑ i, neg i)
    (vanish : ∑ i, (pos i : ℂ)*ζ^i.val = ∑ i, (neg i : ℂ)*ζ^i.val) :
    ∀ i, pos i = neg i := by
  let coeff : Fin p → ℤ := fun i => (pos i : ℤ) - neg i
  have total : ∑ i, coeff i = 0 := by
    simp only [coeff, Finset.sum_sub_distrib]
    exact_mod_cast (sub_eq_zero.mpr (show ((∑ i, pos i : ℕ) : ℤ) = ((∑ i, neg i : ℕ) : ℤ) by exact_mod_cast size))
  have zero : ∑ i, (coeff i : ℂ)*ζ^i.val = 0 := by
    simpa only [coeff, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      sub_eq_zero] using vanish
  intro i
  have hi := balanced prime primitive coeff total zero i
  dsimp only [coeff] at hi
  exact_mod_cast sub_eq_zero.mp hi

end Residues

end H2Chords

/-! Exact signed degree-six support certificate for the determinant of three
chord intersections on twelve labelled endpoints. Analytic coordinate changes
and the geometric distinctness of the resulting intersections are not assumed
or asserted in this file. -/
namespace H2ChordSeparation
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def positiveTerms : List (List ℕ) := [
  [0, 1, 2, 4, 5, 8],
  [0, 1, 2, 4, 5, 9],
  [0, 1, 2, 4, 10, 11],
  [0, 1, 2, 5, 10, 11],
  [0, 1, 2, 6, 7, 10],
  [0, 1, 2, 6, 7, 11],
  [0, 1, 2, 6, 8, 9],
  [0, 1, 2, 7, 8, 9],
  [0, 1, 3, 4, 5, 8],
  [0, 1, 3, 4, 5, 9],
  [0, 1, 3, 4, 10, 11],
  [0, 1, 3, 5, 10, 11],
  [0, 1, 3, 6, 7, 10],
  [0, 1, 3, 6, 7, 11],
  [0, 1, 3, 6, 8, 9],
  [0, 1, 3, 7, 8, 9],
  [0, 1, 4, 5, 6, 10],
  [0, 1, 4, 5, 6, 11],
  [0, 1, 4, 5, 7, 10],
  [0, 1, 4, 5, 7, 11],
  [0, 1, 4, 6, 7, 8],
  [0, 1, 4, 6, 7, 9],
  [0, 1, 4, 8, 9, 10],
  [0, 1, 4, 8, 9, 11],
  [0, 1, 5, 6, 7, 8],
  [0, 1, 5, 6, 7, 9],
  [0, 1, 5, 8, 9, 10],
  [0, 1, 5, 8, 9, 11],
  [0, 1, 6, 8, 10, 11],
  [0, 1, 6, 9, 10, 11],
  [0, 1, 7, 8, 10, 11],
  [0, 1, 7, 9, 10, 11],
  [0, 2, 3, 4, 5, 10],
  [0, 2, 3, 4, 5, 11],
  [0, 2, 3, 4, 8, 9],
  [0, 2, 3, 5, 8, 9],
  [0, 2, 3, 6, 7, 8],
  [0, 2, 3, 6, 7, 9],
  [0, 2, 3, 6, 10, 11],
  [0, 2, 3, 7, 10, 11],
  [0, 4, 5, 6, 8, 9],
  [0, 4, 5, 7, 8, 9],
  [0, 4, 5, 8, 10, 11],
  [0, 4, 5, 9, 10, 11],
  [0, 4, 6, 7, 10, 11],
  [0, 5, 6, 7, 10, 11],
  [0, 6, 7, 8, 9, 10],
  [0, 6, 7, 8, 9, 11],
  [1, 2, 3, 4, 5, 10],
  [1, 2, 3, 4, 5, 11],
  [1, 2, 3, 4, 8, 9],
  [1, 2, 3, 5, 8, 9],
  [1, 2, 3, 6, 7, 8],
  [1, 2, 3, 6, 7, 9],
  [1, 2, 3, 6, 10, 11],
  [1, 2, 3, 7, 10, 11],
  [1, 4, 5, 6, 8, 9],
  [1, 4, 5, 7, 8, 9],
  [1, 4, 5, 8, 10, 11],
  [1, 4, 5, 9, 10, 11],
  [1, 4, 6, 7, 10, 11],
  [1, 5, 6, 7, 10, 11],
  [1, 6, 7, 8, 9, 10],
  [1, 6, 7, 8, 9, 11],
  [2, 3, 4, 5, 6, 8],
  [2, 3, 4, 5, 6, 9],
  [2, 3, 4, 5, 7, 8],
  [2, 3, 4, 5, 7, 9],
  [2, 3, 4, 6, 7, 10],
  [2, 3, 4, 6, 7, 11],
  [2, 3, 4, 8, 10, 11],
  [2, 3, 4, 9, 10, 11],
  [2, 3, 5, 6, 7, 10],
  [2, 3, 5, 6, 7, 11],
  [2, 3, 5, 8, 10, 11],
  [2, 3, 5, 9, 10, 11],
  [2, 3, 6, 8, 9, 10],
  [2, 3, 6, 8, 9, 11],
  [2, 3, 7, 8, 9, 10],
  [2, 3, 7, 8, 9, 11],
  [2, 4, 5, 6, 10, 11],
  [2, 4, 5, 7, 10, 11],
  [2, 4, 5, 8, 9, 10],
  [2, 4, 5, 8, 9, 11],
  [2, 4, 6, 7, 8, 9],
  [2, 5, 6, 7, 8, 9],
  [2, 6, 7, 8, 10, 11],
  [2, 6, 7, 9, 10, 11],
  [3, 4, 5, 6, 10, 11],
  [3, 4, 5, 7, 10, 11],
  [3, 4, 5, 8, 9, 10],
  [3, 4, 5, 8, 9, 11],
  [3, 4, 6, 7, 8, 9],
  [3, 5, 6, 7, 8, 9],
  [3, 6, 7, 8, 10, 11],
  [3, 6, 7, 9, 10, 11]
]

def negativeTerms : List (List ℕ) := [
  [0, 1, 2, 4, 5, 10],
  [0, 1, 2, 4, 5, 11],
  [0, 1, 2, 4, 8, 9],
  [0, 1, 2, 5, 8, 9],
  [0, 1, 2, 6, 7, 8],
  [0, 1, 2, 6, 7, 9],
  [0, 1, 2, 6, 10, 11],
  [0, 1, 2, 7, 10, 11],
  [0, 1, 3, 4, 5, 10],
  [0, 1, 3, 4, 5, 11],
  [0, 1, 3, 4, 8, 9],
  [0, 1, 3, 5, 8, 9],
  [0, 1, 3, 6, 7, 8],
  [0, 1, 3, 6, 7, 9],
  [0, 1, 3, 6, 10, 11],
  [0, 1, 3, 7, 10, 11],
  [0, 1, 4, 5, 6, 8],
  [0, 1, 4, 5, 6, 9],
  [0, 1, 4, 5, 7, 8],
  [0, 1, 4, 5, 7, 9],
  [0, 1, 4, 6, 7, 10],
  [0, 1, 4, 6, 7, 11],
  [0, 1, 4, 8, 10, 11],
  [0, 1, 4, 9, 10, 11],
  [0, 1, 5, 6, 7, 10],
  [0, 1, 5, 6, 7, 11],
  [0, 1, 5, 8, 10, 11],
  [0, 1, 5, 9, 10, 11],
  [0, 1, 6, 8, 9, 10],
  [0, 1, 6, 8, 9, 11],
  [0, 1, 7, 8, 9, 10],
  [0, 1, 7, 8, 9, 11],
  [0, 2, 3, 4, 5, 8],
  [0, 2, 3, 4, 5, 9],
  [0, 2, 3, 4, 10, 11],
  [0, 2, 3, 5, 10, 11],
  [0, 2, 3, 6, 7, 10],
  [0, 2, 3, 6, 7, 11],
  [0, 2, 3, 6, 8, 9],
  [0, 2, 3, 7, 8, 9],
  [0, 4, 5, 6, 10, 11],
  [0, 4, 5, 7, 10, 11],
  [0, 4, 5, 8, 9, 10],
  [0, 4, 5, 8, 9, 11],
  [0, 4, 6, 7, 8, 9],
  [0, 5, 6, 7, 8, 9],
  [0, 6, 7, 8, 10, 11],
  [0, 6, 7, 9, 10, 11],
  [1, 2, 3, 4, 5, 8],
  [1, 2, 3, 4, 5, 9],
  [1, 2, 3, 4, 10, 11],
  [1, 2, 3, 5, 10, 11],
  [1, 2, 3, 6, 7, 10],
  [1, 2, 3, 6, 7, 11],
  [1, 2, 3, 6, 8, 9],
  [1, 2, 3, 7, 8, 9],
  [1, 4, 5, 6, 10, 11],
  [1, 4, 5, 7, 10, 11],
  [1, 4, 5, 8, 9, 10],
  [1, 4, 5, 8, 9, 11],
  [1, 4, 6, 7, 8, 9],
  [1, 5, 6, 7, 8, 9],
  [1, 6, 7, 8, 10, 11],
  [1, 6, 7, 9, 10, 11],
  [2, 3, 4, 5, 6, 10],
  [2, 3, 4, 5, 6, 11],
  [2, 3, 4, 5, 7, 10],
  [2, 3, 4, 5, 7, 11],
  [2, 3, 4, 6, 7, 8],
  [2, 3, 4, 6, 7, 9],
  [2, 3, 4, 8, 9, 10],
  [2, 3, 4, 8, 9, 11],
  [2, 3, 5, 6, 7, 8],
  [2, 3, 5, 6, 7, 9],
  [2, 3, 5, 8, 9, 10],
  [2, 3, 5, 8, 9, 11],
  [2, 3, 6, 8, 10, 11],
  [2, 3, 6, 9, 10, 11],
  [2, 3, 7, 8, 10, 11],
  [2, 3, 7, 9, 10, 11],
  [2, 4, 5, 6, 8, 9],
  [2, 4, 5, 7, 8, 9],
  [2, 4, 5, 8, 10, 11],
  [2, 4, 5, 9, 10, 11],
  [2, 4, 6, 7, 10, 11],
  [2, 5, 6, 7, 10, 11],
  [2, 6, 7, 8, 9, 10],
  [2, 6, 7, 8, 9, 11],
  [3, 4, 5, 6, 8, 9],
  [3, 4, 5, 7, 8, 9],
  [3, 4, 5, 8, 10, 11],
  [3, 4, 5, 9, 10, 11],
  [3, 4, 6, 7, 10, 11],
  [3, 5, 6, 7, 10, 11],
  [3, 6, 7, 8, 9, 10],
  [3, 6, 7, 8, 9, 11]
]

/-- All 192 supports are different six-element subsets of the twelve labels;
there are exactly 96 terms of each sign. This is checked by kernel reduction. -/
theorem support_certificate :
    positiveTerms.length = 96 ∧ negativeTerms.length = 96 ∧
    ((positiveTerms ++ negativeTerms).map List.toFinset).Nodup ∧
    ∀ t ∈ positiveTerms ++ negativeTerms,
      t.length = 6 ∧ t.Nodup ∧ ∀ i ∈ t, i < 12 := by decide

def monomial {K : Type*} [CommRing K] (z : ℕ → K) (t : List ℕ) : K :=
  (t.map z).prod

def positiveValue {K : Type*} [CommRing K] (z : ℕ → K) : K :=
  (positiveTerms.map (monomial z)).sum

def negativeValue {K : Type*} [CommRing K] (z : ℕ → K) : K :=
  (negativeTerms.map (monomial z)).sum

def X {K : Type*} [CommRing K] (z : ℕ → K) (i : ℕ) : K :=
  H2Chords.xNumerator (z (4*i)) (z (4*i+1)) (z (4*i+2)) (z (4*i+3))
def Y {K : Type*} [CommRing K] (z : ℕ → K) (i : ℕ) : K :=
  H2Chords.yNumerator (z (4*i)) (z (4*i+1)) (z (4*i+2)) (z (4*i+3))
def Z {K : Type*} [CommRing K] (z : ℕ → K) (i : ℕ) : K :=
  H2Chords.denominator (z (4*i)) (z (4*i+1)) (z (4*i+2)) (z (4*i+3))

def chordDeterminant {K : Type*} [CommRing K] (z : ℕ → K) : K :=
  X z 0 * Y z 1 * Z z 2 + Y z 0 * Z z 1 * X z 2 + Z z 0 * X z 1 * Y z 2 -
  Z z 0 * Y z 1 * X z 2 - Y z 0 * X z 1 * Z z 2 - X z 0 * Z z 1 * Y z 2

/-- Exact expansion of the homogeneous intersection determinant. -/
theorem determinant_expansion {K : Type*} [CommRing K] (z : ℕ → K) :
    chordDeterminant z = positiveValue z - negativeValue z := by
  norm_num [chordDeterminant, X, Y, Z, H2Chords.xNumerator,
    H2Chords.yNumerator, H2Chords.denominator, positiveValue, negativeValue,
    positiveTerms, negativeTerms, monomial]
  ring

/-- Prime-order character separation for balanced, disjoint signed counts. -/
theorem separated_residue_counts {p : ℕ} {ζ : ℂ}
    (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p)
    (pos neg : Fin p → ℕ) (size : ∑ i, pos i = ∑ i, neg i)
    (w : Fin p) (hw : 0 < pos w) (hdisjoint : ∀ i, pos i = 0 ∨ neg i = 0) :
    (∑ i, (pos i : ℂ)*ζ^i.val) ≠ ∑ i, (neg i : ℂ)*ζ^i.val := by
  intro heq
  have hcounts := H2Chords.residue_counts prime primitive pos neg size heq
  rcases hdisjoint w with hp | hn
  · omega
  · have he := hcounts w
    omega





set_option maxHeartbeats 1000000

def residueCount {α : Type*} [DecidableEq α] : List α → α → ℕ
  | [], _ => 0
  | a::l, i => (if i=a then 1 else 0) + residueCount l i

theorem sum_residueCount {α : Type*} [Fintype α] [DecidableEq α] (l : List α) :
    ∑ i, residueCount l i = l.length := by
  induction l with
  | nil => simp [residueCount]
  | cons a l ih => simp [residueCount, Finset.sum_add_distrib, ih, Nat.add_comm]

theorem weighted_residueCount {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (f : α → ℂ) :
    ∑ i, (residueCount l i : ℂ)*f i = (l.map f).sum := by
  induction l with
  | nil => simp [residueCount]
  | cons a l ih =>
    simp [residueCount, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih]

theorem residueCount_pos {α : Type*} [DecidableEq α] (l : List α) (i : α) :
    0 < residueCount l i ↔ i ∈ l := by
  induction l with
  | nil => simp [residueCount]
  | cons a l ih =>
    simp only [residueCount, List.mem_cons]
    split_ifs <;> simp_all

theorem residueCount_zero {α : Type*} [DecidableEq α] (l : List α) (i : α) :
    residueCount l i = 0 ↔ i ∉ l := by
  constructor
  · intro hz hi
    have hp := (residueCount_pos l i).2 hi
    omega
  · intro hi
    by_contra hn
    exact hi ((residueCount_pos l i).1 (Nat.pos_of_ne_zero hn))

theorem separated_lists {p : ℕ} {ζ : ℂ}
    (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p)
    (P N : List (Fin p)) (size : P.length = N.length) (hne : P ≠ [])
    (hsep : ∀ i ∈ P, i ∉ N) :
    (P.map (fun i => ζ^i.val)).sum ≠ (N.map (fun i => ζ^i.val)).sum := by
  cases P with
  | nil => exact (hne rfl).elim
  | cons a P =>
    have hs : ∑ i, residueCount (a::P) i = ∑ i, residueCount N i := by
      rw [sum_residueCount, sum_residueCount, size]
    have ha : 0 < residueCount (a::P) a := (residueCount_pos _ _).2 (by simp)
    have hd : ∀ i, residueCount (a::P) i = 0 ∨ residueCount N i = 0 := by
      intro i
      by_cases hi : i ∈ a::P
      · exact Or.inr ((residueCount_zero _ _).2 (hsep i hi))
      · exact Or.inl ((residueCount_zero _ _).2 hi)
    have hh := separated_residue_counts prime primitive
      (residueCount (a::P)) (residueCount N) hs a ha hd
    simpa only [weighted_residueCount] using hh

def termResidue {p : ℕ} (prime : p.Prime) (labels : ℕ → ℕ) (t : List ℕ) : Fin p :=
  ⟨(t.map labels).sum % p, Nat.mod_lt _ prime.pos⟩

theorem monomial_roots {p : ℕ} {ζ : ℂ} (prime : p.Prime)
    (primitive : IsPrimitiveRoot ζ p) (labels : ℕ → ℕ) (t : List ℕ) :
    monomial (fun i => ζ^(labels i)) t = ζ^(termResidue prime labels t).val := by
  have hp : monomial (fun i => ζ^(labels i)) t = ζ^((t.map labels).sum) := by
    induction t with
    | nil => simp [monomial]
    | cons a t ih => simpa [monomial, pow_add] using congrArg (fun v => ζ^(labels a)*v) ih
  rw [hp]
  exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _).symm primitive.pow_eq_one)

/-- Direct label-residue form: only opposite-sign supports need separation. -/
theorem determinant_nonzero_of_opposite_residues {p : ℕ} {ζ : ℂ}
    (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p) (labels : ℕ → ℕ)
    (hsep : ∀ s ∈ positiveTerms, ∀ t ∈ negativeTerms,
      (s.map labels).sum % p ≠ (t.map labels).sum % p) :
    chordDeterminant (fun i => ζ^(labels i)) ≠ 0 := by
  let P := positiveTerms.map (termResidue prime labels)
  let N := negativeTerms.map (termResidue prime labels)
  have hs : P.length = N.length := by
    simp only [P, N, List.length_map]
    exact support_certificate.1.trans support_certificate.2.1.symm
  have hne : P ≠ [] := by
    intro hz
    have hl : P.length = 96 := by simpa only [P, List.length_map] using support_certificate.1
    rw [hz] at hl
    contradiction
  have hd : ∀ i ∈ P, i ∉ N := by
    intro i hi hn
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hn
    exact hsep s hs t ht (congrArg Fin.val he.symm)
  have hn := separated_lists prime primitive P N hs hne hd
  intro hz
  have heq : positiveValue (fun i => ζ^(labels i)) = negativeValue (fun i => ζ^(labels i)) := by
    have hex := determinant_expansion (fun i => ζ^(labels i))
    rw [hz] at hex
    exact sub_eq_zero.mp hex.symm
  apply hn
  simpa only [positiveValue, negativeValue, P, N, List.map_map,
    Function.comp_def, ← monomial_roots prime primitive labels] using heq

theorem determinant_nonzero_of_separated_terms {p : ℕ} {ζ : ℂ}
    (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p) (labels : ℕ → ℕ)
    (sep : ∀ u ∈ positiveTerms, ∀ v ∈ negativeTerms,
      (u.map labels).sum % p ≠ (v.map labels).sum % p) :
    chordDeterminant (fun i => ζ^(labels i)) ≠ 0 :=
  determinant_nonzero_of_opposite_residues prime primitive labels sep

/-- Opposite-sign supports are disjoint as six-subsets. -/
theorem opposite_supports (s t : List ℕ) (hs : s ∈ positiveTerms) (ht : t ∈ negativeTerms) :
    s.toFinset ≠ t.toFinset := by
  have hn := support_certificate.2.2.1
  rw [List.map_append, List.nodup_append] at hn
  intro he
  exact hn.2.2 s.toFinset (List.mem_map.mpr ⟨s, hs, rfl⟩)
    t.toFinset (List.mem_map.mpr ⟨t, ht, rfl⟩) he

/-- End-to-end algebraic prime-polygon certificate. The label hypothesis says
that different six-subsets of the twelve endpoints have different residue sums. -/
theorem determinant_nonzero {p : ℕ} {ζ : ℂ}
    (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p) (labels : ℕ → ℕ)
    (separated : ∀ s t : Finset ℕ, (∀ i ∈ s, i < 12) → (∀ i ∈ t, i < 12) →
      s.card = 6 → t.card = 6 → s ≠ t →
      (∑ i ∈ s, labels i) % p ≠ (∑ i ∈ t, labels i) % p) :
    chordDeterminant (fun i => ζ^(labels i)) ≠ 0 := by
  apply determinant_nonzero_of_opposite_residues prime primitive labels
  intro s hs t ht
  have hsc := support_certificate.2.2.2 s (List.mem_append_left _ hs)
  have htc := support_certificate.2.2.2 t (List.mem_append_right _ ht)
  have hsr : ∀ i ∈ s.toFinset, i < 12 := by simpa only [List.mem_toFinset] using hsc.2.2
  have htr : ∀ i ∈ t.toFinset, i < 12 := by simpa only [List.mem_toFinset] using htc.2.2
  have hsn : s.toFinset.card = 6 := (List.toFinset_card_of_nodup hsc.2.1).trans hsc.1
  have htn : t.toFinset.card = 6 := (List.toFinset_card_of_nodup htc.2.1).trans htc.1
  have he := separated s.toFinset t.toFinset hsr htr hsn htn (opposite_supports s t hs ht)
  simpa only [List.sum_toFinset labels hsc.2.1, List.sum_toFinset labels htc.2.1] using he

end H2ChordSeparation

/-! Relate the twelve-slot determinant test to a condition on the actual
anchor set: different six-element subsets have different sums modulo p. -/

namespace H2SixSums

open H2ChordSeparation

def Separated {α : Type*} [DecidableEq α] (B : Finset α) (label : α → ℕ) (p : ℕ) : Prop :=
  ∀ u v : List α, u.length = 6 → v.length = 6 → u.Nodup → v.Nodup →
    (∀ x ∈ u, x ∈ B) → (∀ x ∈ v, x ∈ B) →
    (u.map label).sum % p = (v.map label).sum % p → u.toFinset = v.toFinset

def extend {α : Type*} (a : Fin 12 → α) (i : ℕ) : α := a ⟨i % 12,Nat.mod_lt _ (by decide)⟩

theorem extend_inj {α : Type*} {a : Fin 12 → α} (inj : Function.Injective a)
    {i j : ℕ} (hi : i < 12) (hj : j < 12) (eq : extend a i = extend a j) : i = j := by
  have h : i % 12 = j % 12 := congrArg Fin.val (inj eq)
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h

theorem separates_terms {α : Type*} [DecidableEq α] {B : Finset α} {label : α → ℕ} {p : ℕ}
    (sep : Separated B label p) (a : Fin 12 → α) (inj : Function.Injective a)
    (mem : ∀ i, a i ∈ B) (u : List ℕ) (hu : u ∈ positiveTerms)
    (v : List ℕ) (hv : v ∈ negativeTerms) :
    (u.map (fun i => label (extend a i))).sum % p ≠
      (v.map (fun i => label (extend a i))).sum % p := by
  intro eq
  obtain ⟨_,_,distinct,valid⟩ := support_certificate
  obtain ⟨ulen,un,ub⟩ := valid u (List.mem_append_left _ hu)
  obtain ⟨vlen,vn,vb⟩ := valid v (List.mem_append_right _ hv)
  have map_nodup (w : List ℕ) (hn : w.Nodup) (bounded : ∀ i ∈ w, i < 12) :
      (w.map (extend a)).Nodup :=
    hn.map_on (fun i hi j hj => extend_inj inj (bounded i hi) (bounded j hj))
  have map_mem (w : List ℕ) (x : α) (hx : x ∈ w.map (extend a)) : x ∈ B := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact mem _
  have images := sep (u.map (extend a)) (v.map (extend a)) (by simpa using ulen)
    (by simpa using vlen) (map_nodup u un ub) (map_nodup v vn vb)
    (map_mem u) (map_mem v) (by simpa [List.map_map, Function.comp_def] using eq)
  have inclusion (x y : List ℕ) (xb : ∀ i ∈ x, i < 12) (yb : ∀ i ∈ y, i < 12)
      (he : (x.map (extend a)).toFinset = (y.map (extend a)).toFinset) :
      x.toFinset ⊆ y.toFinset := by
    intro i hi
    have hi' := List.mem_toFinset.mp hi
    have him : extend a i ∈ (x.map (extend a)).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi',rfl⟩)
    rw [he] at him
    obtain ⟨j,hj,eqj⟩ := List.mem_map.mp (List.mem_toFinset.mp him)
    have ji := extend_inj inj (yb j hj) (xb i hi') eqj
    exact List.mem_toFinset.mpr (ji ▸ hj)
  have same := Finset.Subset.antisymm (inclusion u v ub vb images) (inclusion v u vb ub images.symm)
  rw [List.map_append] at distinct
  have apart := List.disjoint_left.mp distinct.disjoint
  exact apart (List.mem_map.mpr ⟨u,hu,rfl⟩) (List.mem_map.mpr ⟨v,hv,same.symm⟩)

end H2SixSums

namespace H2CircleGeometry

open EuclideanGeometry H2Chords
open scoped ComplexConjugate Classical

noncomputable def coord (p : ℝ²) : ℂ := ⟨p 0,p 1⟩

theorem coord_smul_add (t : ℝ) (v o : ℝ²) :
    coord (t • v + o) = (t : ℂ) * coord v + coord o := by
  apply Complex.ext <;> simp [coord, Complex.mul_re, Complex.mul_im, smul_eq_mul]

theorem coord_lineMap (t : ℝ) (a b : ℝ²) :
    coord (AffineMap.lineMap a b t) = (1-(t : ℂ))*coord a + (t : ℂ)*coord b := by
  rw [AffineMap.lineMap_apply_module]
  apply Complex.ext <;> simp [coord, Complex.mul_re, Complex.mul_im, smul_eq_mul]

theorem circle_power {ζ : ℂ} {p : ℕ} (h : IsPrimitiveRoot ζ p) (hp : p ≠ 0) (i : ℕ) :
    ζ^i * conj (ζ^i) = 1 := by
  rw [Complex.mul_conj', norm_pow, h.norm'_eq_one hp]
  simp

theorem on_chord (p a b : ℝ²) (ha : coord a * conj (coord a) = 1)
    (hb : coord b * conj (coord b) = 1) (hp : p ∈ line[ℝ,a,b]) :
    coord p + coord a * coord b * conj (coord p) = coord a + coord b := by
  obtain ⟨t,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [← eq, coord_lineMap]
  simp only [map_add, map_sub, map_one, map_mul, Complex.conj_ofReal]
  linear_combination (1-(t:ℂ))*coord b*ha + (t:ℂ)*coord a*hb

def detRows (x y z u v w j k l : ℂ) : ℂ :=
  x*v*l + y*w*j + z*u*k - z*v*j - y*u*l - x*w*k

theorem collinear_zero (p q r : ℝ²) (col : Collinear ℝ ({p,q,r} : Set ℝ²)) :
    detRows (coord p) (conj (coord p)) 1 (coord q) (conj (coord q)) 1
      (coord r) (conj (coord r)) 1 = 0 := by
  obtain ⟨o,v,span⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  obtain ⟨s,hs⟩ := span p (by simp)
  obtain ⟨t,ht⟩ := span q (by simp)
  obtain ⟨u,hu⟩ := span r (by simp)
  rw [hs,ht,hu]
  simp only [vadd_eq_add, coord_smul_add, map_add, map_mul, Complex.conj_ofReal, detRows]
  ring

theorem numerators (p a b c d : ℝ²)
    (ha : coord a * conj (coord a) = 1) (hb : coord b * conj (coord b) = 1)
    (hc : coord c * conj (coord c) = 1) (hd : coord d * conj (coord d) = 1)
    (left : p ∈ line[ℝ,a,b]) (right : p ∈ line[ℝ,c,d]) :
    xNumerator (coord a) (coord b) (coord c) (coord d) =
        denominator (coord a) (coord b) (coord c) (coord d)*coord p ∧
    yNumerator (coord a) (coord b) (coord c) (coord d) =
        denominator (coord a) (coord b) (coord c) (coord d)*conj (coord p) := by
  have h₁ := on_chord p a b ha hb left
  have h₂ := on_chord p c d hc hd right
  constructor
  · unfold xNumerator denominator
    linear_combination coord a*coord b*h₂ - coord c*coord d*h₁
  · unfold yNumerator denominator
    linear_combination h₁-h₂

theorem scaled_collinear_zero (p q r : ℝ²) (col : Collinear ℝ ({p,q,r} : Set ℝ²))
    (s t u : ℂ) :
    detRows (s*coord p) (s*conj (coord p)) s (t*coord q) (t*conj (coord q)) t
      (u*coord r) (u*conj (coord r)) u = 0 := by
  have h := collinear_zero p q r col
  unfold detRows at *
  linear_combination (s*t*u)*h

end H2CircleGeometry

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace H2DistinctEndpoints

open EuclideanGeometry H2Check H2IndependentWitness
open scoped Classical

def CleanTripleTest (B : Finset ℝ²) : Prop :=
  ∀ a : Fin 12 → ℝ², Function.Injective a → (∀ i, a i ∈ B) →
  ∀ p q r : ℝ², p≠q → p≠r → q≠r →
    p∈line[ℝ,a 0,a 1] → p∈line[ℝ,a 2,a 3] →
    q∈line[ℝ,a 4,a 5] → q∈line[ℝ,a 6,a 7] →
    r∈line[ℝ,a 8,a 9] → r∈line[ℝ,a 10,a 11] →
    ¬Collinear ℝ ({p,q,r}:Set ℝ²)

theorem independent_of_test (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (valid : ∀ p∈T\B, Witnesses B p (W p)) (test : CleanTripleTest B) :
    IndependentTriples T B W := by
  classical
  intro p hp q hq r hr pq pr qr dpq dpr dqr
  have cp := distinct_endpoints (Finset.mem_sdiff.mp hp).2 (valid p hp)
  have cq := distinct_endpoints (Finset.mem_sdiff.mp hq).2 (valid q hq)
  have cr := distinct_endpoints (Finset.mem_sdiff.mp hr).2 (valid r hr)
  rcases valid p hp with ⟨a,ha,b,hb,c,hc,d,hd,ep,_,_,_,pl,prl⟩
  rcases valid q hq with ⟨e,he,f,hf,g,hg,h,hh,eq,_,_,_,ql,qrl⟩
  rcases valid r hr with ⟨i,hi,j,hj,k,hk,l,hl,er,_,_,_,rl,rrl⟩
  let tuple : Fin 12 → ℝ² := ![a,b,c,d,e,f,g,h,i,j,k,l]
  have allIndices : (Finset.univ : Finset (Fin 12))={0,1,2,3,4,5,6,7,8,9,10,11} := by decide
  have image : Finset.univ.image tuple = W p ∪ W q ∪ W r := by
    rw [allIndices]
    ext x
    simp [tuple,ep,eq,er]
    tauto
  have disj : Disjoint (W p ∪ W q) (W r) := Finset.disjoint_union_left.mpr ⟨dpr,dqr⟩
  have size : (Finset.univ.image tuple).card=12 := by
    rw [image,Finset.card_union_of_disjoint disj,Finset.card_union_of_disjoint dpq,cp,cq,cr]
  have injective : Function.Injective tuple := by
    have on := Finset.card_image_iff.mp (show (Finset.univ.image tuple).card=Finset.univ.card by simpa using size)
    intro x y xy
    exact on (Finset.mem_univ x) (Finset.mem_univ y) xy
  apply test tuple injective (by
    intro z
    fin_cases z <;> simp [tuple,ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl]) p q r pq pr qr
  · simpa [tuple] using pl
  · simpa [tuple] using prl
  · simpa [tuple] using ql
  · simpa [tuple] using qrl
  · simpa [tuple] using rl
  · simpa [tuple] using rrl

theorem finite_bound (T B : Finset ℝ²)
    (cap : NonCollinearFor 5 (T:Set ℝ²)) (generated : Generated T B)
    (test : CleanTripleTest B) :
    (linesWithPointsFor 4 (T:Set ℝ²)).ncard ≤ 17*B.card*T.card := by
  obtain ⟨W,valid,_⟩ := generated_shared_bound T B cap generated
  have bound := H2IndependentWitness.finite_bound T B B W cap Finset.Subset.rfl valid
    (independent_of_test T B W valid test)
  nlinarith only [bound]

theorem sparse (s C : ℕ) (T B : Finset ℝ²)
    (large : (17*s)^2*C+1≤T.card) (cap : NonCollinearFor 5 (T:Set ℝ²))
    (cheap : B.card^2≤C*T.card) (generated : Generated T B) (test : CleanTripleTest B) :
    s*(linesWithPointsFor 4 (T:Set ℝ²)).ncard<T.card^2 := by
  have bound := finite_bound T B cap generated test
  have positive : 0<T.card := by omega
  have square : (s*17*B.card)^2<T.card^2 := calc
    _ = (17*s)^2*B.card^2 := by ring
    _ ≤ (17*s)^2*(C*T.card) := Nat.mul_le_mul_left _ cheap
    _ = ((17*s)^2*C)*T.card := by ring
    _ < T.card*T.card := Nat.mul_lt_mul_of_pos_right (by omega) positive
    _ = _ := by ring
  have factor : s*17*B.card<T.card := by
    by_contra! bad
    have h := Nat.pow_le_pow_left bad 2
    omega
  calc
    _ ≤ s*(17*B.card*T.card) := Nat.mul_le_mul_left _ bound
    _ = (s*17*B.card)*T.card := by ring
    _ < T.card*T.card := Nat.mul_lt_mul_of_pos_right factor positive
    _ = _ := by ring

end H2DistinctEndpoints

namespace H2TwoSharedPairs
open EuclideanGeometry H2Check H2IndependentWitness
open scoped Classical
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Every triple in a four-set has an edge, so the four-set has two edges. -/
theorem two_edges {α : Type*} [DecidableEq α] (U : Finset α) (ρ : Finset α → Prop)
    [DecidablePred ρ] (hU : U.card = 4)
    (triples : ∀ V ⊆ U, V.card = 3 → ∃ e ⊆ V, e.card = 2 ∧ ρ e) :
    2 ≤ ((U.powersetCard 2).filter ρ).card := by
  obtain ⟨V, hVU, hV⟩ := Finset.exists_subset_card_eq (show 3 ≤ U.card by omega)
  obtain ⟨e, heV, he2, heρ⟩ := triples V hVU hV
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have hpU : p ∈ U := hVU (heV hp)
  have herase : (U.erase p).card = 3 := by rw [Finset.card_erase_of_mem hpU, hU]
  obtain ⟨f, hfU, hf2, hfρ⟩ := triples (U.erase p) (Finset.erase_subset _ _) herase
  have hne : e ≠ f := by
    intro heq
    have hp' := hfU (heq ▸ hp)
    exact (Finset.mem_erase.mp hp').1 rfl
  have he : e ∈ (U.powersetCard 2).filter ρ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨heV.trans hVU, he2⟩, heρ⟩
  have hf : f ∈ (U.powersetCard 2).filter ρ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hfU.trans (Finset.erase_subset _ _), hf2⟩, hfρ⟩
  have sub : ({e,f} : Finset (Finset α)) ⊆ (U.powersetCard 2).filter ρ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa [hne] using Finset.card_le_card sub

noncomputable def goodPairs (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) : Finset (Finset ℝ²) :=
  ((T\B).powersetCard 2).filter (fun e => ∃ a∈B, ∀ p∈e, a∈W p)

def avoidingLines (T B : Finset ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  {L ∈ linesWithPointsFor 4 (T:Set ℝ²) | ∀ a∈B, a∉L}

noncomputable def lineFinset (T B : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  (finite_four T).toFinset.filter (fun L => ∀ a∈B, a∉L)

@[simp] theorem mem_lineFinset (T B : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    L ∈ lineFinset T B ↔ L ∈ avoidingLines T B := by
  simp [lineFinset, avoidingLines]

theorem goodPairs_bound (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) :
    (goodPairs T B W).card ≤ ∑ a∈B, (((T\B).filter (fun p => a∈W p)).card.choose 2) := by
  classical
  have sub : goodPairs T B W ⊆ B.biUnion (fun a => ((T\B).filter (fun p => a∈W p)).powersetCard 2) := by
    intro e he
    obtain ⟨he, a, ha, hw⟩ := Finset.mem_filter.mp he
    obtain ⟨het, he2⟩ := Finset.mem_powersetCard.mp he
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, Finset.mem_powersetCard.mpr ⟨?_, he2⟩⟩
    intro p hp
    exact Finset.mem_filter.mpr ⟨het hp, hw p hp⟩
  calc (goodPairs T B W).card ≤ (B.biUnion (fun a => ((T\B).filter (fun p => a∈W p)).powersetCard 2)).card := Finset.card_le_card sub
       _ ≤ ∑ a∈B, (((T\B).filter (fun p => a∈W p)).powersetCard 2).card := Finset.card_biUnion_le
       _ = _ := by simp only [Finset.card_powersetCard]

private theorem collinear_on_line (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (T:Set ℝ²)) (p q r : ℝ²)
    (hp : p∈L) (hq : q∈L) (hr : r∈L) : Collinear ℝ ({p,q,r}:Set ℝ²) := by
  rcases hL.1 with ⟨a,_,b,_,_,rfl⟩
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b-ᵥa,?_⟩
  intro x hx
  have hx' : x∈line[ℝ,a,b] := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx'
  exact ⟨t,ht.symm⟩

/-- Each anchor-avoiding four-line uses at least two distinct shared point pairs. -/
theorem double_count (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (independent : IndependentTriples T B W)
    (wsub : ∀ p∈T\B, W p ⊆ B) :
    2*(avoidingLines T B).ncard ≤
      ∑ a∈B, (((T\B).filter (fun p => a∈W p)).card.choose 2) := by
  classical
  let F := lineFinset T B
  let P := goodPairs T B W
  let incident (L : AffineSubspace ℝ ℝ²) (e : Finset ℝ²) := ∀ p∈e, p∈L
  have row (L) (hLF : L∈F) : 2 ≤ (P.bipartiteAbove incident L).card := by
    obtain ⟨hL, avoid⟩ := (mem_lineFinset T B L).mp hLF
    let U := (T\B).filter (fun p => p∈L)
    have ueq : U = T.filter (fun p => p∈L) := by
      ext p
      constructor
      · intro hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩
      · intro hp
        obtain ⟨hpT,hpL⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpT,fun hpB => avoid p hpB hpL⟩,hpL⟩
    have hU : U.card=4 := by
      rw [ueq]
      have eq : ((T.filter (fun p => p∈L):Finset ℝ²):Set ℝ²)=(L:Set ℝ²)∩T := by ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset,eq]
      exact hL.2
    let ρ (e : Finset ℝ²) := ∃ a∈B, ∀ p∈e, a∈W p
    have triples (V : Finset ℝ²) (hVU : V⊆U) (hV : V.card=3) : ∃ e⊆V,e.card=2∧ρ e := by
      obtain ⟨p,q,r,pq,pr,qr,eq⟩ := Finset.card_eq_three.mp hV
      have pp : p∈V := by simp [eq]
      have qq : q∈V := by simp [eq]
      have rr : r∈V := by simp [eq]
      have on (x) (hx:x∈V) : x∈T\B ∧ x∈L := Finset.mem_filter.mp (hVU hx)
      have edge (x y) (hx:x∈V) (hy:y∈V) (xy:x≠y) (h : ¬Disjoint (W x) (W y)) :
          ∃ e⊆V,e.card=2∧ρ e := by
        obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp h
        refine ⟨{x,y},?_,by simp [xy],a,wsub x (on x hx).1 ha,?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
        · intro z hz
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
      by_cases hpq : Disjoint (W p) (W q)
      · by_cases hpr : Disjoint (W p) (W r)
        · by_cases hqr : Disjoint (W q) (W r)
          · exact (independent p (on p pp).1 q (on q qq).1 r (on r rr).1 pq pr qr hpq hpr hqr
              (collinear_on_line L hL p q r (on p pp).2 (on q qq).2 (on r rr).2)).elim
          · exact edge q r qq rr qr hqr
        · exact edge p r pp rr pr hpr
      · exact edge p q pp qq pq hpq
    have two := two_edges U ρ hU triples
    apply two.trans (Finset.card_le_card ?_)
    intro e he
    obtain ⟨he,hρ⟩ := Finset.mem_filter.mp he
    obtain ⟨heU,he2⟩ := Finset.mem_powersetCard.mp he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,he2⟩,hρ⟩,?_⟩
    · exact heU.trans (Finset.filter_subset _ _)
    · intro p hp
      exact (Finset.mem_filter.mp (heU hp)).2
  have col (e) (he : e∈P) : (F.bipartiteBelow incident e).card ≤ 1 := by
    obtain ⟨he,_⟩ := Finset.mem_filter.mp he
    obtain ⟨_,he2⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨p,q,pq,rfl⟩ := Finset.card_eq_two.mp he2
    have identify (L) (hL : L∈F.bipartiteBelow incident ({p,q}:Finset ℝ²)) : line[ℝ,p,q]=L := by
      obtain ⟨hLF, on⟩ := Finset.mem_filter.mp hL
      have hL := ((mem_lineFinset T B L).mp hLF).1
      rcases hL.1 with ⟨a,_,b,_,_,rfl⟩
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (on p (by simp)) (on q (by simp)) pq
    apply Finset.card_le_one.mpr
    intro L hL R hR
    exact (identify L hL).symm.trans (identify R hR)
  have count := Finset.card_nsmul_le_card_nsmul (R:=ℕ) incident row col
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at count
  have cardeq : F.card=(avoidingLines T B).ncard := by
    have eq : (F:Set (AffineSubspace ℝ ℝ²))=avoidingLines T B := by ext L; exact mem_lineFinset T B L
    rw [← eq, Set.ncard_coe_finset]
  rw [cardeq] at count
  have hcount : 2*(avoidingLines T B).ncard ≤ P.card := by
    simpa only [mul_comm] using count
  exact hcount.trans (goodPairs_bound T B W)

theorem double_count_of_test (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (valid : ∀ p∈T\B, Witnesses B p (W p)) (test : H2DistinctEndpoints.CleanTripleTest B) :
    2*(avoidingLines T B).ncard ≤
      ∑ a∈B, (((T\B).filter (fun p => a∈W p)).card.choose 2) := by
  apply double_count T B W (H2DistinctEndpoints.independent_of_test T B W valid test)
  intro p hp a ha
  rcases valid p hp with ⟨u,hu,v,hv,w,hw,x,hx,eq,_,_,_,_,_⟩
  rw [eq] at ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> assumption

end H2TwoSharedPairs

/-! Sharp counting of exactly-four lines through selected points.
No no-five hypothesis is required for these exactly-four line counts. -/

namespace H2AnchorPencils

open EuclideanGeometry
open scoped Classical

theorem finite_four (T : Finset ℝ²) : (linesWithPointsFor 4 (T:Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ,p,q]) T.finite_toSet).subset
  rintro L ⟨⟨p,hp,q,hq,_,eq⟩,_⟩
  exact ⟨p,hp,q,hq,eq⟩

theorem four_points (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (rich : L∈linesWithPointsFor 4 (T:Set ℝ²)) :
    (T.filter (fun p => p∈L)).card=4 := by
  classical
  have eq : ((T.filter (fun p => p∈L):Finset ℝ²):Set ℝ²)=(L:Set ℝ²)∩T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset,eq]
  exact rich.2

theorem line_eq (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (rich : L∈linesWithPointsFor 4 (T:Set ℝ²)) (a p : ℝ²)
    (al : a∈L) (pl : p∈L) (ne : a≠p) : line[ℝ,a,p]=L := by
  rcases rich.1 with ⟨u,_,v,_,_,rfl⟩
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne al pl ne

theorem pencil (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (rich : ∀ L∈F,L∈linesWithPointsFor 4 (T:Set ℝ²))
    (a : ℝ²) (inside : a∈T) :
    3*(F.filter (fun L => a∈L)).card≤T.card-1 := by
  classical
  let A := F.filter (fun L => a∈L)
  let others (L : AffineSubspace ℝ ℝ²) := (T.filter (fun p => p∈L)).erase a
  have disjoint : (A:Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM ne
    obtain ⟨lf,al⟩ := Finset.mem_filter.mp hL
    obtain ⟨mf,am⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨pa,hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨_,hp'⟩ := Finset.mem_erase.mp hp'
    have left := line_eq T L (rich L lf) a p al (Finset.mem_filter.mp hp).2 pa.symm
    have right := line_eq T M (rich M mf) a p am (Finset.mem_filter.mp hp').2 pa.symm
    exact ne (left.symm.trans right)
  have card (L) (hL : L∈A) : (others L).card=3 := by
    obtain ⟨lf,al⟩ := Finset.mem_filter.mp hL
    change ((T.filter (fun p => p∈L)).erase a).card=3
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨inside,al⟩),
      four_points T L (rich L lf)]
  have sub : A.biUnion others⊆T.erase a := by
    intro p hp
    obtain ⟨L,_,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨pa,hp⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_erase.mpr ⟨pa,(Finset.mem_filter.mp hp).1⟩
  calc
    _ = ∑ L∈A,(others L).card := by rw [Finset.sum_congr rfl card]; simp [A,mul_comm]
    _ = (A.biUnion others).card := (Finset.card_biUnion disjoint).symm
    _ ≤ (T.erase a).card := Finset.card_le_card sub
    _ = _ := Finset.card_erase_of_mem inside

theorem marked_finset (T B : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (sub : B⊆T) (rich : ∀ L∈F,L∈linesWithPointsFor 4 (T:Set ℝ²)) :
    3*(F.filter (fun L => ∃ a∈B,a∈L)).card≤B.card*(T.card-1) := by
  classical
  have cover : F.filter (fun L => ∃ a∈B,a∈L)⊆
      B.biUnion (fun a => F.filter (fun L => a∈L)) := by
    intro L hL
    obtain ⟨lf,a,ab,al⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨a,ab,Finset.mem_filter.mpr ⟨lf,al⟩⟩
  have count := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  calc
    _ ≤ 3*∑ a∈B,(F.filter (fun L => a∈L)).card := Nat.mul_le_mul_left _ count
    _ = ∑ a∈B,3*(F.filter (fun L => a∈L)).card := Finset.mul_sum ..
    _ ≤ ∑ _∈B,(T.card-1) := Finset.sum_le_sum (fun a ha => pencil T F rich a (sub ha))
    _ = _ := by simp

theorem anchor_meeting (T B : Finset ℝ²) (sub : B⊆T) :
    3*({L∈linesWithPointsFor 4 (T:Set ℝ²) | ∃ a∈B,a∈L}).ncard≤
      B.card*(T.card-1) := by
  classical
  let F := (finite_four T).toFinset
  have eq : {L∈linesWithPointsFor 4 (T:Set ℝ²) | ∃ a∈B,a∈L} =
      ((F.filter (fun L => ∃ a∈B,a∈L)):Set (AffineSubspace ℝ ℝ²)) := by
    ext L
    simp [F]
  rw [eq,Set.ncard_coe_finset]
  exact marked_finset T B F sub (fun L hL => (Set.Finite.mem_toFinset _).mp hL)

end H2AnchorPencils

namespace H2SharedPairCount

open EuclideanGeometry H2Check
open scoped Classical

noncomputable def uses (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (a : ℝ²) : Finset ℝ² :=
  (T\B).filter fun p => a∈W p

theorem witness_subset {B S : Finset ℝ²} {p : ℝ²} (h : Witnesses B p S) : S⊆B := by
  rcases h with ⟨a,ha,b,hb,c,hc,d,hd,rfl,_⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem other_endpoint {B S : Finset ℝ²} {p a : ℝ²}
    (h : Witnesses B p S) (ha : a∈S) :
    ∃ b∈B, a≠b ∧ p∈line[ℝ,a,b] := by
  rcases h with ⟨x,hx,y,hy,z,hz,w,hw,rfl,xy,zw,_,pl,pr⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨y,hy,xy,pl⟩
  · exact ⟨x,hx,xy.symm,by simpa only [Set.pair_comm a x] using pl⟩
  · exact ⟨w,hw,zw,pr⟩
  · exact ⟨z,hz,zw.symm,by simpa only [Set.pair_comm a z] using pr⟩

theorem secant_nonanchors (T B : Finset ℝ²) (cap : NonCollinearFor 5 (T:Set ℝ²))
    (sub : B⊆T) {a b : ℝ²} (ha : a∈B) (hb : b∈B) (ab : a≠b) :
    ((T\B).filter fun p => p∈line[ℝ,a,b]).card≤2 := by
  classical
  let X := (T\B).filter fun p => p∈line[ℝ,a,b]
  let Y := X∪{a,b}
  have apart : Disjoint X ({a,b}:Finset ℝ²) := by
    apply Finset.disjoint_left.mpr
    intro p hp hin
    have outside := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
    simp only [Finset.mem_insert,Finset.mem_singleton] at hin
    rcases hin with rfl | rfl
    · exact outside ha
    · exact outside hb
  have size : Y.card=X.card+2 := by
    rw [show Y=X∪{a,b} from rfl,Finset.card_union_of_disjoint apart]
    simp [ab]
  have inside : Y⊆T := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact sub ha
      · exact sub hb
  have on : ∀ p∈Y, p∈line[ℝ,a,b] := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_filter.mp hp).2
    · exact subset_affineSpan ℝ _ (by simpa using hp)
  have bound : Y.card≤4 := by
    by_contra! large
    obtain ⟨U,small,five⟩ := Finset.exists_subset_card_eq (show 5≤Y.card by omega)
    apply cap (U:Set ℝ²) (Finset.coe_subset.mpr (small.trans inside))
      U.finite_toSet (by simpa using five)
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨a,b-ᵥa,?_⟩
    intro p hp
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (on p (small hp))
    exact ⟨t,ht.symm⟩
  change X.card≤2
  omega

theorem uses_bound (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (cap : NonCollinearFor 5 (T:Set ℝ²)) (sub : B⊆T)
    (valid : ∀ p∈T\B,Witnesses B p (W p)) {a : ℝ²} (ha : a∈B) :
    (uses T B W a).card≤2*(B.card-1) := by
  classical
  let hit (b : ℝ²) := (T\B).filter fun p => p∈line[ℝ,a,b]
  have covered : uses T B W a ⊆ (B.erase a).biUnion hit := by
    intro p hp
    obtain ⟨pn,aw⟩ := Finset.mem_filter.mp hp
    obtain ⟨b,hb,ne,on⟩ := other_endpoint (valid p pn) aw
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_erase.mpr ⟨ne.symm,hb⟩,
      Finset.mem_filter.mpr ⟨pn,on⟩⟩
  calc
    _ ≤ ((B.erase a).biUnion hit).card := Finset.card_le_card covered
    _ ≤ ∑ b∈B.erase a,(hit b).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈B.erase a,2 := Finset.sum_le_sum fun b hb =>
      secant_nonanchors T B cap sub ha (Finset.mem_erase.mp hb).2
        (Finset.mem_erase.mp hb).1.symm
    _ = _ := by simp [Finset.card_erase_of_mem ha,mul_comm]

theorem total_uses (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (valid : ∀ p∈T\B,Witnesses B p (W p)) :
    ∑ a∈B,(uses T B W a).card=4*(T\B).card := by
  classical
  have row (p) (hp : p∈T\B) :
      (B.filter fun a => a∈W p)=W p := by
    ext a
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => witness_subset (valid p hp) h)
  calc
    _ = ∑ p∈T\B,(B.filter fun a => a∈W p).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a p => a∈W p)
    _ = ∑ _∈T\B,4 := Finset.sum_congr rfl fun p hp => by
      rw [row p hp]
      exact distinct_endpoints (Finset.mem_sdiff.mp hp).2 (valid p hp)
    _ = _ := by simp [mul_comm]

theorem unordered_bound (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (cap : NonCollinearFor 5 (T:Set ℝ²)) (sub : B⊆T)
    (valid : ∀ p∈T\B,Witnesses B p (W p)) :
    ∑ a∈B,((uses T B W a).card.choose 2)≤4*B.card*(T\B).card := by
  classical
  have pointwise (a) (ha : a∈B) :
      ((uses T B W a).card.choose 2)≤B.card*(uses T B W a).card := by
    have bound := uses_bound T B W cap sub valid ha
    have square : (uses T B W a).card*((uses T B W a).card-1)≤
        2*(B.card*(uses T B W a).card) := by
      nlinarith [Nat.sub_le (uses T B W a).card 1,Nat.sub_le B.card 1]
    rw [Nat.choose_two_right]
    have divided := Nat.div_le_div_right (c:=2) square
    simpa using divided
  calc
    _ ≤ ∑ a∈B,B.card*(uses T B W a).card := Finset.sum_le_sum pointwise
    _ = B.card*(∑ a∈B,(uses T B W a).card) := (Finset.mul_sum ..).symm
    _ = _ := by rw [total_uses T B W valid]; ring

end H2SharedPairCount

namespace H2CleanBound
open EuclideanGeometry H2Check
open scoped Classical

theorem refined (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (cap : NonCollinearFor 5 (T:Set ℝ²)) (sub : B⊆T)
    (valid : ∀ p∈T\B, Witnesses B p (W p))
    (test : H2DistinctEndpoints.CleanTripleTest B) :
    3*(linesWithPointsFor 4 (T:Set ℝ²)).ncard ≤
      6*B.card*(T\B).card+B.card*(T.card-1) := by
  classical
  let M := {L∈linesWithPointsFor 4 (T:Set ℝ²) | ∃ a∈B,a∈L}
  let A := H2TwoSharedPairs.avoidingLines T B
  have cover : linesWithPointsFor 4 (T:Set ℝ²) ⊆ M∪A := by
    intro L hL
    by_cases h : ∃ a∈B,a∈L
    · exact Or.inl ⟨hL,h⟩
    · exact Or.inr ⟨hL,by simpa using h⟩
  have finite : (M∪A).Finite := (H2AnchorPencils.finite_four T).subset (by
    intro L hL
    rcases hL with h | h <;> exact h.1)
  have total := (Set.ncard_le_ncard cover finite).trans (Set.ncard_union_le M A)
  have pencil := H2AnchorPencils.anchor_meeting T B sub
  have shared := H2TwoSharedPairs.double_count_of_test T B W valid test
  have bound := H2SharedPairCount.unordered_bound T B W cap sub valid
  change 3*M.ncard≤_ at pencil
  change 2*A.ncard≤_ at shared
  change _≤_ at bound
  have avoid : A.ncard≤2*B.card*(T\B).card := by
    change (∑ a∈B, (((T\B).filter fun p => a∈W p).card.choose 2))≤_ at bound
    nlinarith
  nlinarith

theorem bound (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (cap : NonCollinearFor 5 (T:Set ℝ²)) (sub : B⊆T)
    (valid : ∀ p∈T\B, Witnesses B p (W p))
    (test : H2DistinctEndpoints.CleanTripleTest B) :
    3*(linesWithPointsFor 4 (T:Set ℝ²)).ncard ≤ 7*B.card*T.card := by
  have h := refined T B W cap sub valid test
  have small : (T\B).card≤T.card := Finset.card_le_card (Finset.sdiff_subset)
  nlinarith [Nat.sub_le T.card 1]

theorem numerical (L b n C s : ℕ) (count : 3*L≤7*b*n)
    (cheap : b^2≤C*n) (large : (7*s)^2*C<9*n) : s*L<n^2 := by
  have pos : 0<n := by nlinarith
  have square : (7*s*b)^2<(3*n)^2 := by
    have h := Nat.mul_le_mul_left ((7*s)^2) cheap
    have j := Nat.mul_lt_mul_of_pos_right large pos
    nlinarith
  have factor : 7*s*b<3*n := by
    nlinarith [sq_nonneg (7*(s:ℤ)*b-3*n)]
  have h := Nat.mul_le_mul_left s count
  have j := Nat.mul_lt_mul_of_pos_right factor pos
  nlinarith

theorem sparse (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (C s : ℕ)
    (cap : NonCollinearFor 5 (T:Set ℝ²)) (sub : B⊆T)
    (valid : ∀ p∈T\B, Witnesses B p (W p))
    (test : H2DistinctEndpoints.CleanTripleTest B)
    (cheap : B.card^2≤C*T.card) (large : (7*s)^2*C<9*T.card) :
    s*(linesWithPointsFor 4 (T:Set ℝ²)).ncard<T.card^2 :=
  numerical _ _ _ C s (bound T B W cap sub valid test) cheap large

end H2CleanBound

/-! H2 for anchors on a prime-order regular polygon whose six-element
subsets have different sums of corner labels modulo the polygon order. -/

namespace H2PrimeAnchors

open EuclideanGeometry H2Check H2ChordSeparation H2CircleGeometry H2SixSums
open scoped ComplexConjugate Classical

theorem determinant_zero (a : Fin 12 → ℝ²)
    (unit : ∀ i, coord (a i)*conj (coord (a i)) = 1)
    (p q r : ℝ²) (pl : p∈line[ℝ,a 0,a 1]) (pr : p∈line[ℝ,a 2,a 3])
    (ql : q∈line[ℝ,a 4,a 5]) (qr : q∈line[ℝ,a 6,a 7])
    (rl : r∈line[ℝ,a 8,a 9]) (rr : r∈line[ℝ,a 10,a 11])
    (col : Collinear ℝ ({p,q,r} : Set ℝ²)) :
    chordDeterminant (fun i => coord (extend a i)) = 0 := by
  let z : ℕ → ℂ := fun i => coord (extend a i)
  obtain ⟨px,py⟩ := numerators p _ _ _ _ (unit 0) (unit 1) (unit 2) (unit 3) pl pr
  obtain ⟨qx,qy⟩ := numerators q _ _ _ _ (unit 4) (unit 5) (unit 6) (unit 7) ql qr
  obtain ⟨rx,ry⟩ := numerators r _ _ _ _ (unit 8) (unit 9) (unit 10) (unit 11) rl rr
  change X z 0 = Z z 0 * coord p at px
  change Y z 0 = Z z 0 * conj (coord p) at py
  change X z 1 = Z z 1 * coord q at qx
  change Y z 1 = Z z 1 * conj (coord q) at qy
  change X z 2 = Z z 2 * coord r at rx
  change Y z 2 = Z z 2 * conj (coord r) at ry
  change chordDeterminant z = 0
  unfold chordDeterminant
  rw [px,py,qx,qy,rx,ry]
  exact scaled_collinear_zero p q r col (Z z 0) (Z z 1) (Z z 2)

def PolygonAnchors (B : Finset ℝ²) : Prop :=
  ∃ (p : ℕ) (ζ : ℂ) (label : ℝ² → ℕ), p.Prime ∧ IsPrimitiveRoot ζ p ∧
    (∀ a ∈ B, coord a = ζ ^ label a) ∧ Separated B label p

theorem clean_triples (B : Finset ℝ²) (shape : PolygonAnchors B) :
    H2DistinctEndpoints.CleanTripleTest B := by
  obtain ⟨k,ζ,label,prime,primitive,position,sep⟩ := shape
  intro a inj mem p q r _ _ _ pl pr ql qr rl rr col
  let labels : ℕ → ℕ := fun i => label (extend a i)
  have unit (i : Fin 12) : coord (a i)*conj (coord (a i)) = 1 := by
    rw [position _ (mem i)]
    exact circle_power primitive prime.ne_zero _
  have zero := determinant_zero a unit p q r pl pr ql qr rl rr col
  have coords : (fun i => coord (extend a i)) = (fun i => ζ^(labels i)) := by
    funext i
    exact position _ (mem _)
  rw [coords] at zero
  exact determinant_nonzero_of_separated_terms prime primitive labels
    (separates_terms sep a inj mem) zero

theorem finite_bound (T B : Finset ℝ²) (cap : NonCollinearFor 5 (T:Set ℝ²))
    (sub : B ⊆ T) (gen : Generated T B) (shape : PolygonAnchors B) :
    3*(linesWithPointsFor 4 (T:Set ℝ²)).ncard ≤ 7*B.card*T.card := by
  obtain ⟨W,valid,_⟩ := generated_shared_bound T B cap gen
  exact H2CleanBound.bound T B W cap sub valid (clean_triples B shape)

/-- All thresholds s and budgets C, for this arithmetically specified
family of actual planar anchor sets. -/
theorem sparse (s C : ℕ) :
    ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card^2 ≤ C*T.card →
      Generated T B → PolygonAnchors B →
      s*(linesWithPointsFor 4 (T:Set ℝ²)).ncard < T.card^2 := by
  refine ⟨(7*s)^2*C/9+1,?_⟩
  intro T B large cap sub cheap gen shape
  apply H2CleanBound.numerical _ _ _ C s (finite_bound T B cap sub gen shape) cheap
  omega

end H2PrimeAnchors

#print axioms H2PrimeAnchors.finite_bound
#print axioms H2PrimeAnchors.sparse
