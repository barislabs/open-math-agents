import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
Credit: AI agents by Baris Ari (@barislabs)

An affine digit cycle with base A*t has no nontrivial state, even
if the digit bounds and edge equations are required only eventually.
The constant coefficients force the offsets to be the states 0 and 1.
The linear and quadratic coefficients then force all digit slopes to vanish.
-/

namespace OMA.A336744ZeroIntercept

/-- A weak increase around a finite permutation is pointwise equality. -/
private theorem eq_of_monotone_perm {ι : Type*} [Fintype ι] (next : ι ≃ ι)
    (f : ι → ℤ) (h : ∀ i, f i ≤ f (next i)) (i : ι) : f i = f (next i) := by
  classical
  have hsum : (∑ j, (f (next j) - f j)) = 0 := by
    rw [Finset.sum_sub_distrib, next.sum_comp f, sub_self]
  have hz := (Fintype.sum_eq_zero_iff_of_nonneg (fun j => sub_nonneg.mpr (h j))).mp hsum
  have hzero : f (next i) - f i = 0 := congrFun hz i
  exact (sub_eq_zero.mp hzero).symm

/-- An eventually nonnegative affine integer function has nonnegative slope. -/
private theorem slope_nonneg {x dx T : ℤ} (h : ∀ t : ℤ, T ≤ t → 0 ≤ x + dx * t) :
    0 ≤ dx := by
  by_contra! hn
  let v := max T 0 + |x| + 1
  have hv : 0 ≤ v := by dsimp [v]; have := le_max_right T (0 : ℤ); linarith [abs_nonneg x]
  have hvT : T ≤ v := by dsimp [v]; linarith [le_max_left T (0 : ℤ), abs_nonneg x]
  have hxv : x < v := by dsimp [v]; linarith [le_max_right T (0 : ℤ), le_abs_self x]
  have hm := mul_le_mul_of_nonneg_right (show dx ≤ -1 by omega) hv
  linarith [h v hvT]

/-- All fixed-length affine digit templates with base A*t collapse to 0 and 1. -/
theorem affine_cycle_only_trivial {ι : Type*} [Fintype ι] (next : ι ≃ ι)
    {A T : ℤ} (hA : 0 < A) (x y top dx dy : ι → ℤ)
    (hlo : ∀ i t, T ≤ t → 0 ≤ x i + dx i * t)
    (hhi : ∀ i t, T ≤ t → 0 ≤ y i + dy i * t ∧ y i + dy i * t < A * t)
    (edge : ∀ i t, T ≤ t →
      (x i + dx i * t) ^ 2 + (y i + dy i * t) ^ 2 + top i ^ 2 =
        (x (next i) + dx (next i) * t) + A * t * (y (next i) + dy (next i) * t) +
          top (next i) * (A * t) ^ 2) :
    ∀ i, (x i = 0 ∨ x i = 1) ∧ y i = 0 ∧ top i = 0 ∧ dx i = 0 ∧ dy i = 0 := by
  have hdx (i : ι) : 0 ≤ dx i := slope_nonneg (hlo i)
  have hdy (i : ι) : 0 ≤ dy i := slope_nonneg (fun t ht => (hhi i t ht).1)
  have h₂ (i : ι) : dx i ^ 2 + dy i ^ 2 = A * dy (next i) + top (next i) * A ^ 2 := by
    have he : 2 * (dx i ^ 2 + dy i ^ 2) = 2 * (A * dy (next i) + top (next i) * A ^ 2) := by
      linear_combination edge i (T + 2) (by omega) -
        2 * edge i (T + 1) (by omega) + edge i T le_rfl
    omega
  have h₁ (i : ι) : 2 * x i * dx i + 2 * y i * dy i = dx (next i) + A * y (next i) := by
    linear_combination edge i (T + 1) (by omega) - edge i T le_rfl - (2 * T + 1) * h₂ i
  have h₀ (i : ι) : x i ^ 2 + y i ^ 2 + top i ^ 2 = x (next i) := by
    linear_combination edge i T le_rfl - T * h₁ i - T ^ 2 * h₂ i
  have hx_sq (i : ι) := Int.le_self_sq (x i)
  have hx_same := eq_of_monotone_perm next x fun i => by
    linarith [hx_sq i, h₀ i, sq_nonneg (y i), sq_nonneg (top i)]
  have hzero (i : ι) : y i ^ 2 = 0 ∧ top i ^ 2 = 0 := by
    constructor <;> linarith [hx_same i, hx_sq i, h₀ i, sq_nonneg (y i), sq_nonneg (top i)]
  have hyz (i : ι) : y i = 0 := sq_eq_zero_iff.mp (hzero i).1
  have htz (i : ι) : top i = 0 := sq_eq_zero_iff.mp (hzero i).2
  have hx01 (i : ι) : x i = 0 ∨ x i = 1 := by
    apply eq_zero_or_one_of_sq_eq_self
    simpa [hyz, htz] using (h₀ i).trans (hx_same i).symm
  have hdx_edge (i : ι) : 2 * x i * dx i = dx (next i) := by
    simpa [hyz] using h₁ i
  have hdx_zero (i : ι) (hi : x i = 0) : dx i = 0 := by
    have hxpre := hx_same (next.symm i)
    rw [next.apply_symm_apply, hi] at hxpre
    simpa [hxpre] using (hdx_edge (next.symm i)).symm
  have hdx_same := eq_of_monotone_perm next dx fun i => by
    rcases hx01 i with h | h
    · rw [hdx_zero i h]
      exact hdx (next i)
    · rw [← hdx_edge i, h, mul_one]
      linarith [hdx i]
  have hdxz (i : ι) : dx i = 0 := by
    rcases hx01 i with h | h
    · exact hdx_zero i h
    · have hh := hdx_edge i
      rw [h, mul_one, ← hdx_same i] at hh
      omega
  have hdy_lt (i : ι) : dy i < A := by
    have h := (hhi i (max T 1) (le_max_left _ _)).2
    rw [hyz, zero_add] at h
    by_contra! he
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right he (by omega))) h
  have hdy_edge (i : ι) : dy i ^ 2 = A * dy (next i) := by
    simpa [hdxz, htz] using h₂ i
  have hdy_same := eq_of_monotone_perm next (fun i => -dy i) fun i => by
    have hh := mul_nonneg (hdy i) (sub_nonneg.mpr (hdy_lt i).le)
    have hp : A * dy (next i) ≤ A * dy i := by nlinarith [hdy_edge i]
    change -dy i ≤ -dy (next i)
    by_contra! hn
    exact (not_lt_of_ge hp) (mul_lt_mul_of_pos_left (by omega) hA)
  intro i
  have he : dy (next i) = dy i := by
    have h : -dy i = -dy (next i) := hdy_same i
    omega
  have hprod : dy i * (dy i - A) = 0 := by nlinarith [hdy_edge i, he]
  have hzero : dy i = 0 := (mul_eq_zero.mp hprod).resolve_right (by have := hdy_lt i; omega)
  exact ⟨hx01 i, hyz i, htz i, hdxz i, hzero⟩

end OMA.A336744ZeroIntercept

#print axioms OMA.A336744ZeroIntercept.affine_cycle_only_trivial
