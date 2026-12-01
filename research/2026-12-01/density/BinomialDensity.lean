import AcceptedH1
import RotationSparsity
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Density-one sign agreement for MSE 5133875

The exact R1 binomial has real part of (1 + 2πi)^(n+1). After normalisation,
the window 4^(n+1) shrinks geometrically. Positive integer powers with real value
would give a root of unity and make π algebraic. The Fourier estimate then
puts all sufficiently late sign disagreements inside the shrinking window.

AI agents by Baris Ari
-/

open Filter Finset
open scoped Classical Topology
open OMA.S_mse_5133875 RotationSparsity

namespace MSE5133875

/-- The unnormalised binomial base. -/
private noncomputable def binomialBase (x : ℝ) : ℂ := 1 + (x : ℂ) * Complex.I

/-- The corresponding unit complex number. -/
private noncomputable def direction (x : ℝ) : ℂ :=
  binomialBase x / (‖binomialBase x‖ : ℂ)

/-- The real part of the binomial base is one. -/
private theorem base_re (x : ℝ) : (binomialBase x).re = 1 := by
  simp [binomialBase, Complex.mul_re]

/-- The modulus of the binomial base is positive. -/
private theorem base_norm_pos (x : ℝ) : 0 < ‖binomialBase x‖ := by
  apply norm_pos_iff.mpr
  intro h
  have := congrArg Complex.re h
  simp [base_re] at this

/-- Dividing by the modulus puts the base on the unit circle. -/
private theorem norm_direction (x : ℝ) : ‖direction x‖ = 1 := by
  rw [direction, norm_div, Complex.norm_real, Real.norm_of_nonneg (base_norm_pos x).le,
    div_self (base_norm_pos x).ne']

/-- A positive real factor relates powers of the base and its unit direction. -/
private theorem base_pow (x : ℝ) (d : ℕ) :
    binomialBase x ^ d = (‖binomialBase x‖ ^ d : ℝ) * direction x ^ d := by
  rw [Complex.ofReal_pow, ← mul_pow]
  congr 1
  rw [direction, mul_div_cancel₀ _ (by exact_mod_cast (base_norm_pos x).ne')]

/-- A positive integer power with real value would make x algebraic. -/
private theorem direction_im_ne_zero {x : ℝ} (hx : Transcendental ℚ (x : ℂ))
    {d : ℕ} (hd : 0 < d) : (direction x ^ d).im ≠ 0 := by
  intro him
  let b := binomialBase x
  have hbim : (b ^ d).im = 0 := by
    rw [base_pow, Complex.im_ofReal_mul, him, mul_zero]
  have hb : b ≠ 0 := norm_pos_iff.mp (base_norm_pos x)
  have hc : (starRingEnd ℂ) b ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hb
  let u := b / (starRingEnd ℂ) b
  have hu : u ^ d = 1 := by
    dsimp only [u]
    rw [div_pow, ← map_pow, Complex.conj_eq_iff_im.mpr hbim, div_self (pow_ne_zero d hb)]
  have hu_alg : IsAlgebraic ℚ u :=
    IsAlgebraic.of_pow hd (hu ▸ isAlgebraic_one)
  have h1 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have hI : IsAlgebraic ℚ Complex.I := Complex.isIntegral_rat_I.isAlgebraic
  have he : (u - 1) / (Complex.I * (u + 1)) = (x : ℂ) := by
    have hconj : (starRingEnd ℂ) b = 1 - (x : ℂ) * Complex.I := by
      simp [b, binomialBase, sub_eq_add_neg]
    have hden : 1 - (x : ℂ) * Complex.I ≠ 0 := hconj ▸ hc
    have hplus : u + 1 = 2 / (1 - (x : ℂ) * Complex.I) := by
      dsimp only [u]
      rw [hconj]
      dsimp only [b, binomialBase]
      field_simp [hden]
      ring
    have hminus : u - 1 = (2 * (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I) := by
      dsimp only [u]
      rw [hconj]
      dsimp only [b, binomialBase]
      field_simp [hden]
      ring
    rw [hplus, hminus]
    field_simp [hden, Complex.I_ne_zero]
  apply hx
  rw [← he, div_eq_mul_inv]
  exact (hu_alg.sub h1).mul (hI.mul (hu_alg.add h1)).inv

section
open Complex

-- The next two lemmas are from the accepted H1 proof.

/-- The even and odd positions in an interval of even length. -/
private theorem sum_adjacent_pairs (f : ℕ → ℝ) (r : ℕ) :
    ∑ j ∈ range (2 * r), f j = ∑ j ∈ range r, (f (2 * j) + f (2 * j + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = 2 * r+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

/-- The even terms of the complex binomial expansion give the real part. -/
private theorem re_binomial (x : ℝ) (m : ℕ) :
    ((1 + (x : ℂ) * I) ^ m).re =
      ∑ j ∈ range (m + 1), (-1 : ℝ)^j * (m.choose (2 * j) : ℝ) * x^(2 * j) := by
  have h : (1 + (x : ℂ) * I) ^ m = ∑ k ∈ range (2*(m + 1)),
      ((x : ℂ) * I)^k * (m.choose k : ℂ) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    have hmk : m < k := by have := not_lt.mp (fun h => hk (mem_range.mpr h)); omega
    rw [Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, mul_zero]
  rw [h, Complex.re_sum, sum_adjacent_pairs]
  refine sum_congr rfl fun j _ => ?_
  have hi : I ^ (2 * j) = (((-1 : ℝ)^j : ℝ) : ℂ) := by
    rw [pow_mul, I_sq, Complex.ofReal_pow]
    norm_num
  rw [mul_pow, mul_pow, pow_succ I, hi]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]
  ring

end

/-- The real part of the binomial base gives the precise upstream polynomial. -/
private theorem poly_eq (n : ℕ) :
    P n = (binomialBase (2 * Real.pi) ^ (n + 1)).re := by
  simpa [P, binomialBase] using (re_binomial (2 * Real.pi) (n + 1)).symm

/-- The modulus of the first binomial base exceeds the separation scale four. -/
private theorem four_lt_base_norm : 4 < ‖binomialBase (2 * Real.pi)‖ := by
  have him : (binomialBase (2 * Real.pi)).im = 2 * Real.pi := by
    simp [binomialBase, Complex.mul_im]
  have h := Complex.abs_im_le_norm (binomialBase (2 * Real.pi))
  rw [him, abs_of_pos (by positivity)] at h
  linarith [Real.pi_gt_three]

/-- The moving window that corresponds to the exact R1 threshold. -/
private noncomputable def window (n : ℕ) : ℝ :=
  (4 / ‖binomialBase (2 * Real.pi)‖) ^ (n + 1)

/-- The normalised window shrinks to zero. -/
private theorem window_tendsto : Tendsto window atTop (𝓝 0) := by
  have h₀ : 0 ≤ 4 / ‖binomialBase (2 * Real.pi)‖ := by positivity
  have h₁ : 4 / ‖binomialBase (2 * Real.pi)‖ < 1 :=
    (div_lt_one (base_norm_pos _)).mpr four_lt_base_norm
  change Tendsto (fun n : ℕ => (4 / ‖binomialBase (2 * Real.pi)‖) ^ (n + 1)) atTop (𝓝 0)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).comp (tendsto_add_atTop_nat 1)

/-- The exact R1 threshold is the shrinking window on the unit circle. -/
private theorem small_poly_iff (n : ℕ) :
    |P n| ≤ (4 : ℝ) ^ (n + 1) ↔
      |(direction (2 * Real.pi) ^ (n + 1)).re| ≤ window n := by
  have hpos : 0 < ‖binomialBase (2 * Real.pi)‖ ^ (n + 1) := pow_pos (base_norm_pos _) _
  rw [poly_eq, base_pow, Complex.re_ofReal_mul, abs_mul, abs_of_pos hpos, window,
    div_pow, le_div_iff₀ hpos, mul_comm]

/-- From transcendence of π, every finite collection of positive gaps is non-resonant. -/
private theorem pi_direction_im_ne_zero (hπ : Transcendental ℚ (Real.pi : ℂ))
    (d : ℕ) (hd : 0 < d) : (direction (2 * Real.pi) ^ d).im ≠ 0 := by
  apply direction_im_ne_zero _ hd
  intro h
  apply hπ
  have hhalf : IsAlgebraic ℚ ((1 / 2 : ℚ) : ℂ) := isAlgebraic_ratCast ℚ _
  have he : ((1 / 2 : ℚ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
    push_cast
    ring
  rw [← he]
  exact hhalf.mul h

/-- For each D, sufficiently late near-zero binomial values have gaps greater than D. -/
theorem binomial_exception_gaps_of_transcendence (hπ : Transcendental ℚ (Real.pi : ℂ))
    (D : ℕ) : ∃ T : ℕ, ∀ ⦃a b : ℕ⦄, T ≤ a → a < b →
    |P a| ≤ (4 : ℝ) ^ (a + 1) → |P b| ≤ (4 : ℝ) ^ (b + 1) → D < b - a := by
  obtain ⟨T, hT⟩ := eventually_gaps_of_small_re (norm_direction _) window_tendsto D
    (fun d hd _ => pi_direction_im_ne_zero hπ d hd)
  refine ⟨T, ?_⟩
  intro a b ha hab hp hq
  exact hT ha hab ((small_poly_iff a).mp hp) ((small_poly_iff b).mp hq)

/-- The exceptional binomial values below the R1 threshold have natural density zero. -/
theorem binomial_exception_density_of_transcendence (hπ : Transcendental ℚ (Real.pi : ℂ)) :
    Tendsto (fraction (fun n => |P n| ≤ (4 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
  apply tendsto_fraction_zero_of_gaps
  intro D
  obtain ⟨T, hT⟩ := binomial_exception_gaps_of_transcendence hπ D
  refine ⟨T, ?_⟩
  intro a b ha hab hp hq
  exact (hT ha hab hp hq).le

/-- At a late index outside the window, the accepted Fourier tail gives matching signs. -/
private theorem signs_agree_outside_window (n : ℕ) (hn : 6 ≤ n)
    (hp : (4 : ℝ) ^ (n + 1) < |P n|) : SignType.sign (P n) = SignType.sign (Q n) := by
  let L := 2 * (n.factorial : ℝ) * (Real.exp 1 - 1) ^ (n + 1) /
    (1 + 4 * Real.pi ^ 2) ^ (n + 1)
  have hL : 0 < L := by
    have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    dsimp [L]
    positivity
  have hscale : 2 * (7 / 2 : ℝ) ^ (n + 1) ≤ 4 ^ (n + 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n + 1 by omega)
    rw [hk, pow_add, pow_add, ← mul_assoc]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by positivity) (by positivity)
  have h : |Q n / L - P n| < |P n| :=
    ((OMA.solution n (by omega)).trans hscale).trans_lt hp
  rcases lt_or_ge (P n) 0 with hn | hn
  · rw [abs_of_neg hn, abs_lt] at h
    have hq : Q n / L < 0 := by linarith [h.2]
    have hq' : Q n < 0 := by
      by_contra! hnonneg
      exact (div_nonneg hnonneg hL.le).not_gt hq
    rw [sign_neg hn, sign_neg hq']
  · rw [abs_of_nonneg hn, abs_lt] at h
    have hq : 0 < Q n / L := by linarith [h.1]
    rw [sign_pos (show 0 < P n by linarith [h.1, h.2]),
      sign_pos ((div_pos_iff_of_pos_right hL).mp hq)]

/-- From transcendence of π, the signs disagree on a set of natural density zero. -/
theorem sign_disagreement_density_of_transcendence (hπ : Transcendental ℚ (Real.pi : ℂ)) :
    Tendsto (fraction (fun n => SignType.sign (P n) ≠ SignType.sign (Q n))) atTop (𝓝 0) := by
  apply tendsto_fraction_zero_of_gaps
  intro D
  obtain ⟨T, hT⟩ := binomial_exception_gaps_of_transcendence hπ D
  refine ⟨max 6 T, ?_⟩
  intro a b ha hab hp hq
  have hbad (i : ℕ) (hi : 6 ≤ i) (hs : SignType.sign (P i) ≠ SignType.sign (Q i)) :
      |P i| ≤ (4 : ℝ) ^ (i + 1) := le_of_not_gt fun h => hs (signs_agree_outside_window i hi h)
  exact (hT (by omega) hab (hbad a (by omega) hp) (hbad b (by omega) hq)).le

/-- From transcendence of π, the signs agree on a set of natural density one. -/
theorem sign_agreement_density_of_transcendence (hπ : Transcendental ℚ (Real.pi : ℂ)) :
    Tendsto (fraction (fun n => SignType.sign (P n) = SignType.sign (Q n))) atTop (𝓝 1) := by
  exact tendsto_fraction_one_of_not (sign_disagreement_density_of_transcendence hπ)

end MSE5133875
