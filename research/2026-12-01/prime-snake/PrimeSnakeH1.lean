import LogRelativeGaps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import OMAReductions.R_mo_322491_R1

/-!
Credit: AI agents by Baris Ari

These implications target the landed H1. A positive increase of Chebyshev's
theta function on a short interval supplies a prime there. An exponential
PNT error for psi gives the required inverse-log-square error for theta.
-/

namespace SnakeProduct

open Asymptotics Filter Finset Real
open OMA.S_mo_322491 (q)

/-- The prime coordinates tend to infinity. -/
private lemma tendsto_q : Tendsto q atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
  unfold q
  exact_mod_cast (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n)

/-- The landed H1 follows from the logarithmic gap estimate for consecutive primes. -/
theorem h1_of_log_gap (C r : ℝ) (hC : 0 ≤ C) (hr : 0 < r)
    (hgap : ∀ᶠ n : ℕ in atTop,
      q (n + 1) - q n ≤ C * (q n / log (q n) ^ (1 + r))) :
    OMA.R_mo_322491_R1.H1 := by
  have hmono : StrictMono q := by
    intro a b hab
    unfold q
    exact_mod_cast Nat.nth_strictMono Nat.infinite_setOfPred_prime hab
  have hp (n : ℕ) : 0 < q n := by
    unfold q
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have hlog := (tendsto_log_atTop.comp tendsto_q).eventually_ge_atTop 1
  have hs := summable_of_log_gap q hmono C r hC hr (by
    filter_upwards [hlog, hgap] with n hn hg
    refine ⟨hn, hp n, (div_le_iff₀ (hp n)).mpr ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact hg)
  exact hs.comp_injective (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))

/-- An eventual bound on prime-free intervals at scale x / log² x suffices for H1. -/
theorem h1_of_prime_in_interval (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (x / log x ^ 2)) :
    OMA.R_mo_322491_R1.H1 := by
  apply h1_of_log_gap C 1 hC one_pos
  filter_upwards [tendsto_q.eventually h] with n hn
  obtain ⟨p, hp, hlt, hle⟩ := hn
  change q n < (p : ℝ) at hlt
  change (p : ℝ) ≤ q n + C * (q n / log (q n) ^ 2) at hle
  have hnext : q (n + 1) ≤ (p : ℝ) := by
    by_contra! hlt'
    unfold q at hlt hlt'
    exact (not_le_of_gt (by exact_mod_cast hlt))
      (Nat.le_nth_of_lt_nth_succ (by exact_mod_cast hlt') hp)
  norm_num [rpow_ofNat]
  linarith only [hnext, hle]

/-- Strict theta growth on an interval implies the existence of a prime there. -/
private lemma exists_prime_of_theta_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hθ : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  by_contra! h
  have heq : Nat.primesLE ⌊x⌋₊ = Nat.primesLE ⌊y⌋₊ := by
    ext p
    simp only [Nat.mem_primesLE, Nat.le_floor_iff hx, Nat.le_floor_iff (hx.trans hxy)]
    exact ⟨fun ⟨hpx, hp⟩ => ⟨hpx.trans hxy, hp⟩,
      fun ⟨hpy, hp⟩ => ⟨le_of_not_gt fun hlt => (h p hp hlt).not_ge hpy, hp⟩⟩
  exact hθ.ne (by simp only [Chebyshev.theta_eq_sum_primesLE, heq])

/-- An inverse-log-square error in theta supplies primes in the required short intervals. -/
theorem h1_of_theta_error
    (h : (Chebyshev.theta - id) =O[atTop] fun x => x / log x ^ 2) :
    OMA.R_mo_322491_R1.H1 := by
  obtain ⟨C, hC, herr⟩ := h.exists_pos
  apply h1_of_prime_in_interval (3 * C + 1) (by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.mp herr.bound
  have hlog2 : Tendsto (fun x : ℝ => log x ^ (2 : ℕ)) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop X, eventually_gt_atTop 1,
    hlog2.eventually_ge_atTop (3 * C + 1)] with x hx hxp hdenom
  let y := x + (3 * C + 1) * (x / log x ^ 2)
  have hx0 : 0 < x := zero_lt_one.trans hxp
  have hl : 0 < log x := log_pos hxp
  have hxy : x ≤ y := le_add_of_nonneg_right (by positivity)
  have hly := log_le_log hx0 hxy
  have hy2 : y ≤ 2 * x := by
    change x + (3 * C + 1) * (x / log x ^ 2) ≤ 2 * x
    rw [two_mul, add_le_add_iff_left, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hl), mul_comm x]
    exact mul_le_mul_of_nonneg_right hdenom hx0.le
  have hscale : y / log y ^ 2 ≤ 2 * (x / log x ^ 2) := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_left (hx0.le.trans hxy) (sq_pos_of_pos hl)
      (pow_le_pow_left₀ hl.le hly 2)).trans (div_le_div_of_nonneg_right hy2 (sq_nonneg _))
  have herror (t : ℝ) (ht : x ≤ t) : |Chebyshev.theta t - t| ≤ C * (t / log t ^ 2) := by
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hx0.le.trans ht) (sq_nonneg _))]
      using hX t (hx.trans ht)
  have hθ : Chebyshev.theta x < Chebyshev.theta y := by
    have hs := mul_le_mul_of_nonneg_left hscale hC.le
    have hpos := div_pos hx0 (sq_pos_of_pos hl)
    linarith only [(abs_le.mp (herror x le_rfl)).2, (abs_le.mp (herror y hxy)).1,
      hs, hpos, (show y = x + (3 * C + 1) * (x / log x ^ 2) from rfl)]
  exact exists_prime_of_theta_lt hx0.le hxy hθ

/-- The prime powers contribute at most the inverse-log-square error scale. -/
private lemma sqrt_le_log_square_scale :
    sqrt =O[atTop] fun x => x / log x ^ 2 := by
  have hl := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) 2 (by norm_num)).bound one_pos
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hl, eventually_gt_atTop (1 : ℝ)] with x hxp hx
  have hx0 := zero_lt_one.trans hx
  have hlog := log_pos hx
  rw [rpow_ofNat, ← sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (sqrt_nonneg _), one_mul] at hxp
  simp only [Real.norm_of_nonneg (sqrt_nonneg _)]
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).2
  exact (mul_le_mul_of_nonneg_left hxp (sqrt_nonneg _)).trans_eq (mul_self_sqrt hx0.le)

/-- An inverse-log-square error in psi suffices, using the pinned psi-to-theta bound. -/
theorem h1_of_psi_error
    (h : (Chebyshev.psi - id) =O[atTop] fun x => x / log x ^ 2) :
    OMA.R_mo_322491_R1.H1 := by
  apply h1_of_theta_error
  refine (h.sub (Chebyshev.isBigO_psi_sub_theta_sqrt.trans sqrt_le_log_square_scale)).congr_left ?_
  intro x
  simp only [Pi.sub_apply, id_eq]
  ring

/-- The error term of either MediumPNT or StrongPNT implies the landed H1. -/
theorem h1_of_quantitative_pnt
    (a : ℝ) (ha : 0 < a)
    (h : ∃ c > 0, (Chebyshev.psi - id) =O[atTop]
      fun x => x * exp (-c * log x ^ a)) :
    OMA.R_mo_322491_R1.H1 := by
  obtain ⟨c, hc, hPNT⟩ := h
  apply h1_of_psi_error
  have ht := (tendsto_rpow_atTop ha).comp tendsto_log_atTop
  have hdecay : (fun x : ℝ => exp (-c * log x ^ a)) =O[atTop]
      fun x => (log x ^ (2 : ℕ))⁻¹ := by
    refine (isLittleO_exp_neg_mul_rpow_atTop hc (-2 / a) |>.comp_tendsto ht).isBigO.congr'
      EventuallyEq.rfl ?_
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop 0] with x hlog
    change (log x ^ a) ^ (-2 / a) = (log x ^ (2 : ℕ))⁻¹
    rw [← rpow_mul hlog, show a * (-2 / a) = -(2 : ℝ) by field_simp, rpow_neg hlog, rpow_ofNat]
  simpa only [id_eq, div_eq_mul_inv] using hPNT.trans ((isBigO_refl id atTop).mul hdecay)

#print axioms h1_of_log_gap
#print axioms h1_of_prime_in_interval
#print axioms h1_of_theta_error
#print axioms h1_of_psi_error
#print axioms h1_of_quantitative_pnt

end SnakeProduct
