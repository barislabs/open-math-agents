import Mathlib

/-! Projective invariance and the parameter count for copies with fixed cross-ratio. -/

namespace H2CrossRatioCopies

abbrev Coord (K : Type*) := K × K

def bracket {K : Type*} [CommRing K] (p q : Coord K) : K :=
  p.1 * q.2 - p.2 * q.1

def project {K : Type*} [CommRing K] (a b c d : K) (p : Coord K) : Coord K :=
  (a * p.1 + b * p.2, c * p.1 + d * p.2)

theorem bracket_project {K : Type*} [CommRing K] (a b c d : K) (p q : Coord K) :
    bracket (project a b c d p) (project a b c d q) =
      (a * d - b * c) * bracket p q := by
  dsimp [bracket, project]
  ring

def crossRatio {K : Type*} [Field K] (p q r s : Coord K) : K :=
  (bracket p r * bracket q s) / (bracket p s * bracket q r)

theorem project_invariant {K : Type*} [Field K] (a b c d : K) (p q r s : Coord K)
    (invertible : a * d - b * c ≠ 0)
    (ps : bracket p s ≠ 0) (qr : bracket q r ≠ 0) :
    crossRatio (project a b c d p) (project a b c d q)
      (project a b c d r) (project a b c d s) = crossRatio p q r s := by
  simp only [crossRatio, bracket_project]
  field_simp [invertible, ps, qr]

theorem equally_spaced (x step : ℝ) (positive : step ≠ 0) :
    crossRatio (x, 1) (x + step, 1) (x + 2 * step, 1) (x + 3 * step, 1) = 4 / 3 := by
  simp only [crossRatio, bracket, mul_one, one_mul]
  field_simp
  grind

def fourthNumerator {K : Type*} [CommRing K] (a b c ratio : K) : K :=
  ratio * a * (b - c) - b * (a - c)

def fourthDenominator {K : Type*} [CommRing K] (a b c ratio : K) : K :=
  ratio * (b - c) - (a - c)

/-- Clear the cross-ratio equation, then recover the fourth scalar. -/
theorem fourth_coordinate {K : Type*} [Field K] {a b c d ratio : K}
    (ab : a ≠ b) (ac : a ≠ c)
    (record : (a - c) * (b - d) = ratio * (a - d) * (b - c)) :
    fourthDenominator a b c ratio ≠ 0 ∧
      d = fourthNumerator a b c ratio / fourthDenominator a b c ratio := by
  have eq : fourthDenominator a b c ratio * d = fourthNumerator a b c ratio := by
    dsimp [fourthNumerator, fourthDenominator]
    linear_combination record
  have constant : fourthNumerator a b c ratio - a * fourthDenominator a b c ratio =
      (a - b) * (a - c) := by
    dsimp [fourthNumerator, fourthDenominator]
    ring
  have denom : fourthDenominator a b c ratio ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at eq
    rw [zero, ← eq, mul_zero, sub_zero] at constant
    exact (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac)) constant.symm
  refine ⟨denom, (eq_div_iff denom).mpr ?_⟩
  simpa [mul_comm] using eq

theorem sorted_cross_ratio_more_than_one {a b c d : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) :
    1 < crossRatio (a, 1) (b, 1) (c, 1) (d, 1) := by
  have den : 0 < (a - d) * (b - c) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr (ab.trans (bc.trans cd))) (sub_neg.mpr bc)
  have det : 0 < (a - b) * (c - d) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr ab) (sub_neg.mpr cd)
  simp only [crossRatio, bracket, mul_one, one_mul]
  apply (lt_div_iff₀ den).mpr
  nlinarith only [det]

/-- A finite set stable under a dilation of infinite order has no
nonzero finite point. -/
theorem finite_dilation_only_zero {K : Type*} [Field K] (S : Finset K) {ratio : K}
    (nonzero : ratio ≠ 0) (infiniteOrder : ∀ k : ℕ, 0 < k → ratio^k ≠ 1)
    (stable : ∀ x ∈ S, ratio * x ∈ S) {x : K} (inside : x ∈ S) : x = 0 := by
  classical
  by_contra xne
  let orbit (k : ℕ) := ratio^k * x
  have mem (k : ℕ) : orbit k ∈ S := by
    induction k with
    | zero => simpa [orbit] using inside
    | succ k ih =>
      simpa [orbit, pow_succ', mul_assoc] using stable (orbit k) ih
  have distinct (i j : ℕ) (lt : i < j) : orbit i ≠ orbit j := by
    intro same
    have power : ratio^i = ratio^j := mul_right_cancel₀ xne same
    have factor : ratio^i * ratio^(j-i) = ratio^i * 1 := by
      rw [← pow_add, Nat.add_sub_of_le lt.le, mul_one, power]
    exact infiniteOrder (j-i) (Nat.sub_pos_of_lt lt)
      (mul_left_cancel₀ (pow_ne_zero _ nonzero) factor)
  have injective : Function.Injective orbit := by
    intro i j eq
    rcases lt_trichotomy i j with lt | equal | gt
    · exact (distinct i j lt eq).elim
    · exact equal
    · exact (distinct j i gt eq.symm).elim
  have tooMany := Finset.card_le_card_of_injOn orbit
    (s := Finset.range (S.card + 1)) (t := S)
    (fun k _ => mem k) (fun _ _ _ _ eq => injective eq)
  simp only [Finset.card_range] at tooMany
  omega

open Algebra Cardinal in
/-- One algebraic dependence over the coefficient field per copy costs
one transcendence degree. The matrices started jointly independent. -/
theorem bound_copies_by_parameters {K L M : Type u} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] (copies params : ℕ)
    (matrices : ((9 * copies : ℕ) : Cardinal) ≤ trdeg K M)
    (coefficients : trdeg K L ≤ (params : Cardinal))
    (conditioned : trdeg L M ≤ ((8 * copies : ℕ) : Cardinal)) : copies ≤ params := by
  have degreeBound : ((9 * copies : ℕ) : Cardinal) ≤
      (params : Cardinal) + ((8 * copies : ℕ) : Cardinal) := by
    rw [← trdeg_add_eq K L (A := M)] at matrices
    exact matrices.trans (add_le_add coefficients conditioned)
  norm_cast at degreeBound
  omega

/-- The disjoint support count remains valid after at most half the lines
of any copy are lost in completion. -/
theorem surviving_fraction {hits total copies params perCopy : ℝ}
    (copiesNonneg : 0 ≤ copies) (paramsNonneg : 0 ≤ params)
    (hitBound : hits ≤ params * perCopy) (totalBound : copies * perCopy ≤ 2 * total) :
    copies * hits ≤ 2 * params * total := by
  calc
    _ ≤ copies * (params * perCopy) := mul_le_mul_of_nonneg_left hitBound copiesNonneg
    _ = params * (copies * perCopy) := by ring
    _ ≤ params * (2 * total) := mul_le_mul_of_nonneg_left totalBound paramsNonneg
    _ = _ := by ring

#print axioms project_invariant
#print axioms equally_spaced
#print axioms fourth_coordinate
#print axioms sorted_cross_ratio_more_than_one
#print axioms finite_dilation_only_zero
#print axioms bound_copies_by_parameters
#print axioms surviving_fraction

end H2CrossRatioCopies
