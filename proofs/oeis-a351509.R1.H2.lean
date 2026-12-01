import OMAReductions.R_oeis_a351509_R1

/-!
## The Fourier boundary trace for OEIS A351509

The square-root recurrence enters a geometric trap off one, giving analytic
continuation of the normalised limit. Near one the logarithmic recurrence
gives an order-one-quarter bound after cancellation of the leading logarithm.
Cauchy's estimate and radial dominated convergence then identify the Fourier
coefficients of the integrable derivative trace.

Credit: AI agents by Baris Ari
Source: Paul D. Hanna's sequence and Václav Kotesovec's asymptotic conjecture,
https://oeis.org/A351509
Argument: minimumnz, https://github.com/lefttosolve2/open-math-agents/pull/120469
Global trapping code adapted from the checked A351509GlobalTrap.lean at
https://github.com/barislabs/open-math-agents/tree/5f4cc066cf1530050a5bc45ec42901be156df720
-/

namespace A351509Continuation

open Complex Filter Set
open scoped Topology

/-- The rescaled principal square-root recurrence from the registered step. -/
noncomputable def q (t : ℂ) : ℕ → ℂ :=
  Nat.rec 0 (fun _ v => (1 + t * (v - 1)) ^ ((1 : ℂ) / 2))

/-- The error relative to the fixed point one. -/
private noncomputable def e (t : ℂ) (n : ℕ) : ℂ := 1 - q t n

/-- The recurrence in terms of the error from one. -/
private theorem q_succ (t : ℂ) (n : ℕ) :
    q t (n + 1) = (1 - t * e t n) ^ ((1 : ℂ) / 2) := by
  rw [e, ← neg_sub (q t n) 1, mul_neg, sub_neg_eq_add]
  rfl

/-- Taking norms in the difference of squares propagates the error exactly. -/
private theorem norm_step (t : ℂ) (n : ℕ) :
    ‖e t (n + 1)‖ * ‖1 + q t (n + 1)‖ = ‖t‖ * ‖e t n‖ := by
  change ‖1 - q t (n + 1)‖ * _ = _
  rw [← norm_mul, ← norm_mul, mul_comm (1 - _) (1 + _), ← sq_sub_sq, one_pow, q_succ,
    ← cpow_mul_nat]
  norm_num

/-- Every noncritical unit-disk parameter puts the first iterate strictly inside the trap. -/
private theorem first_error_lt_one {t : ℂ} (ht : ‖t‖ ≤ 1) (hne : t ≠ 1) :
    ‖e t 1‖ < 1 := by
  have he : e t 0 = 1 := by simp [e, q]
  have hq : 0 < (q t 1).re := by
    rw [q_succ t 0, he, mul_one, one_div, cpow_inv_two_re, Real.sqrt_pos]
    exact div_pos (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
      (sub_nonneg.mpr ((re_le_norm t).trans ht))) (by norm_num)
  apply lt_of_mul_lt_mul_right _ (norm_nonneg (1 + q t 1))
  rw [one_mul, norm_step t 0, he, norm_one, mul_one]
  exact ht.trans_lt ((lt_add_of_pos_right _ hq).trans_le (re_le_norm (1 + q t 1)))

/-- Each noncritical point of the closed unit disc lies in a strict geometric trap. -/
theorem geometric_error {t : ℂ} (ht : ‖t‖ ≤ 1) (hne : t ≠ 1) :
    let d := ‖1 - q t 1‖
    d < 1 ∧ ∀ n : ℕ, ‖1 - q t (n + 1)‖ ≤ d * ((1 + Real.sqrt (1 - d))⁻¹) ^ n := by
  let d := ‖1 - q t 1‖
  let r := (1 + Real.sqrt (1 - d))⁻¹
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have step (n : ℕ) (hn : ‖e t n‖ ≤ d) : ‖e t (n + 1)‖ ≤ ‖e t n‖ * r := by
    have hprod : (t * e t n).re ≤ d := (re_le_norm _).trans <| by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hn
    have hqr : Real.sqrt (1 - d) ≤ (q t (n + 1)).re := by
      rw [q_succ, one_div, cpow_inv_two_re]
      apply Real.sqrt_le_sqrt
      have h := re_le_norm (1 - t * e t n)
      simp only [sub_re, one_re] at h ⊢
      linarith
    have hden := (add_le_add_right hqr 1).trans (re_le_norm (1 + q t (n + 1)))
    rw [show r = (1 + Real.sqrt (1 - d))⁻¹ from rfl, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    calc _ ≤ ‖e t (n + 1)‖ * ‖1 + q t (n + 1)‖ := by gcongr
         _ = ‖t‖ * ‖e t n‖ := norm_step t n
         _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) ht
  refine ⟨first_error_lt_one ht hne, fun n => ?_⟩
  change ‖e t (n + 1)‖ ≤ d * r ^ n
  induction n with
  | zero => simp [e, d]
  | succ n ih =>
    have hn := ih.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr₀ hr₁))
    rw [pow_succ, ← mul_assoc]
    exact (step (n + 1) hn).trans (mul_le_mul_of_nonneg_right ih hr₀)

/-- The unnormalised iterates converge to one throughout the noncritical closed unit disk. -/
theorem tends_to_one {t : ℂ} (ht : ‖t‖ ≤ 1) (hne : t ≠ 1) :
    Tendsto (q t) atTop (𝓝 1) := by
  obtain ⟨hd, hbound⟩ := geometric_error ht hne
  let d := ‖1 - q t 1‖
  let r := (1 + Real.sqrt (1 - d))⁻¹
  have hr : r < 1 :=
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (Real.sqrt_pos.2 (sub_pos.2 hd)))
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [r]; positivity) hr).const_mul d
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_sub_rev _ (1 : ℂ)]
  exact squeeze_zero (fun _ => norm_nonneg _) hbound (by simpa only [mul_zero] using hl)

/-- A small enough error stays small and contracts at a rate proportional to the parameter. -/
private theorem step_of_small {z : ℂ} {n : ℕ} (hz : ‖z‖ < 101/100)
    (he : ‖e z n‖ < 1/8) :
    ‖e z (n + 1)‖ < 1/8 ∧ ‖e z (n + 1)‖ ≤ (3/5) * ‖z‖ * ‖e z n‖ := by
  have hprod : (z * e z n).re ≤ (101/100 : ℝ) * (1/8) := (re_le_norm _).trans
    (by rw [norm_mul]; gcongr)
  have hqr : (2/3 : ℝ) ≤ (q z (n + 1)).re := by
    have h := re_le_norm (1 - z * e z n)
    rw [q_succ, one_div, cpow_inv_two_re]
    apply Real.le_sqrt_of_sq_le
    simp only [sub_re, one_re] at h ⊢
    linarith
  have hden : (5/3 : ℝ) ≤ ‖1 + q z (n + 1)‖ := by
    have h := re_le_norm (1 + q z (n + 1))
    simp only [add_re, one_re] at h
    linarith
  have hcon : ‖e z (n + 1)‖ ≤ (3/5) * ‖z‖ * ‖e z n‖ := by
    calc ‖e z (n + 1)‖ = (3/5) * (‖e z (n + 1)‖ * (5/3)) := by ring
      _ ≤ (3/5) * (‖e z (n + 1)‖ * ‖1 + q z (n + 1)‖) := by gcongr
      _ = _ := by rw [norm_step]; ring
  have hj : (3/5 : ℝ) * ‖z‖ ≤ 1 := by linarith
  exact ⟨(hcon.trans (mul_le_of_le_one_left (norm_nonneg _) hj)).trans_lt he, hcon⟩

/-- The initial radicand avoids the branch cut off the critical point. -/
theorem one_sub_slit {t : ℂ} (ht : ‖t‖ ≤ 1) (hne : t ≠ 1) : 1 - t ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero]
  by_contra! h
  apply hne
  exact Complex.ext (le_antisymm ((re_le_norm t).trans ht) (sub_nonpos.mp h.1)) h.2
/-- At noncritical parameters, each finite iterate avoids the square-root branch cut. -/
private theorem analyticAt_q {t : ℂ} (ht : ‖t‖ ≤ 1) (hne : t ≠ 1)
    (n : ℕ) : AnalyticAt ℂ (fun z => q z n) t := by
  have hrad {j : ℕ} (hj : j ≠ 0) : ‖t * e t j‖ < 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    obtain ⟨hd, htrap⟩ := geometric_error ht hne
    have hr : (1 + Real.sqrt (1 - ‖1 - q t 1‖))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have he := (htrap k).trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (by positivity) hr))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt (he.trans_lt hd)
  induction n with
  | zero => exact analyticAt_const
  | succ j ih =>
    have hdiff : AnalyticAt ℂ (fun z => 1 - z * (1 - q z j)) t :=
      analyticAt_const.sub (analyticAt_id.mul (analyticAt_const.sub ih))
    have hslit : 1 - t * e t j ∈ slitPlane := by
      by_cases hj : j = 0
      · simpa [hj, e, q] using one_sub_slit ht hne
      · simpa only [sub_eq_add_neg, norm_neg] using
          (mem_slitPlane_of_norm_lt_one (z := -(t * e t j)) (by simpa using hrad hj))
    simpa only [q_succ, e] using
      hdiff.cpow (analyticAt_const (v := (1 : ℂ) / 2)) hslit

/-- Inside a small uniform error trap, later iterates stay holomorphic. -/
private theorem iterate_in_trap {U : Set ℂ} {N : ℕ}
    (h₁ : ∀ z ∈ U, ‖z‖ < 101/100) (hsmall : ∀ z ∈ U, ‖e z N‖ < 1/8)
    (hdiff : ∀ z ∈ U, DifferentiableAt ℂ (fun w => q w N) z) (j : ℕ) :
    ∀ z ∈ U, ‖e z (N + j)‖ < 1/8 ∧ DifferentiableAt ℂ (fun w => q w (N + j)) z := by
  induction j with
  | zero => simpa only [Nat.add_zero] using fun z hz => ⟨hsmall z hz, hdiff z hz⟩
  | succ j ih =>
    intro z hz
    obtain ⟨he, hd⟩ := ih z hz
    refine ⟨(step_of_small (h₁ z hz) he).1, ?_⟩
    have hdiff : DifferentiableAt ℂ (fun w => 1 - w * (1 - q w (N + j))) z :=
      (differentiableAt_const _).sub (differentiableAt_id.mul ((differentiableAt_const _).sub hd))
    have hprod : ‖z * e z (N+j)‖ < 1 := by
      rw [norm_mul]
      calc _ ≤ (101/100 : ℝ) * (1/8) := by gcongr; exact (h₁ z hz).le
         _ < 1 := by norm_num
    have hslit : 1 - z * e z (N+j) ∈ slitPlane := by
      rw [sub_eq_add_neg]
      apply mem_slitPlane_of_norm_lt_one
      simpa only [norm_neg] using hprod
    simpa only [Nat.add_succ, q_succ, e] using hdiff.cpow_const (c := (1 : ℂ) / 2) hslit

/-- The normalised error, whose limit equals the normalised reciprocal limit. -/
private noncomputable def a (z : ℂ) (n : ℕ) : ℂ :=
  e z n / (z/2)^n

/-- The quadratic defect equals the difference of two consecutive normalised errors. -/
private theorem a_step {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    a z (n + 1) - a z n = (e z (n + 1))^2 / (2 : ℂ) / (z/2)^(n + 1) := by
  have hsq : q z (n + 1)^2 = 1 - z * e z n := by
    rw [q_succ, ← cpow_mul_nat]
    norm_num
  have href : e z (n + 1) - (z/2)*e z n = (e z (n + 1))^2 / 2 := by
    unfold e at *
    linear_combination -hsq / 2
  have hden : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  unfold a
  rw [← href, sub_div, pow_succ]
  congr 1
  field_simp

/-- The successive normalised differences have a uniform geometric ratio in the small trap. -/
private theorem a_step_bound {z : ℂ} (hz₀ : 0 < ‖z‖) (hz : ‖z‖ < 101/100)
    (n : ℕ) (he : ‖e z (n + 1)‖ < 1/8) :
    ‖a z (n + 1 + 1) - a z (n + 1)‖ ≤ (4/5) * ‖a z (n + 1) - a z n‖ := by
  have hz' := norm_pos_iff.mp hz₀
  have hc := (step_of_small hz he).2
  rw [a_step hz', a_step hz']
  simp only [norm_div, norm_pow, norm_ofNat]
  rw [pow_succ (‖z‖ / 2) (n + 1)]
  calc
    _ ≤ ((3/5) * ‖z‖ * ‖e z (n + 1)‖)^2 / 2 /
        ((‖z‖ / 2)^(n + 1) * (‖z‖ / 2)) := by gcongr
    _ = ((18/25) * ‖z‖) * (‖e z (n + 1)‖^2 / 2 / (‖z‖ / 2)^(n + 1)) := by
      have hden : (‖z‖ / 2)^ (n + 1) ≠ 0 := by positivity
      field_simp [hden, ne_of_gt hz₀]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The canonical limit of the normalised reciprocal iteration where it converges. -/
noncomputable def B (z : ℂ) : ℂ :=
  limUnder atTop (fun k => ((q z k)⁻¹ - 1) / (z/2)^k)

/-- Entry into the small error disk yields a holomorphic normalised limit on a neighbourhood. -/
theorem continuation_of_small {t : ℂ} {N : ℕ} (ht₀ : 0 < ‖t‖)
    (ht : ‖t‖ < 101/100) (hN : ‖1 - q t N‖ < 1/8)
    (haN : AnalyticAt ℂ (fun z => q z N) t) :
    AnalyticAt ℂ B t := by
  have ht₁ : ‖t‖/2 < ‖t‖ := by linarith
  have hnorm : ContinuousAt (fun z : ℂ => ‖z‖) t := continuous_norm.continuousAt
  have herr : ContinuousAt (fun z => ‖e z N‖) t :=
    (continuousAt_const.sub haN.continuousAt).norm
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.mp
    (((hnorm.eventually_const_lt ht₁).and (hnorm.eventually_lt_const ht)).and
      ((herr.eventually_lt_const hN).and haN.eventually_analyticAt))
  have hsmall := iterate_in_trap (fun z hz => (hU z hz).1.2) (fun z hz => (hU z hz).2.1)
    (fun z hz => (hU z hz).2.2.differentiableAt)
  have hpos (z) (hz : z ∈ U) : 0 < ‖z‖ := (by positivity : 0 < ‖t‖/2).trans (hU z hz).1.1
  have hden (z) (hz : z ∈ U) : z / 2 ≠ 0 :=
    div_ne_zero (norm_pos_iff.mp (hpos z hz)) (by norm_num)
  let G (j : ℕ) (z : ℂ) := a z (N + j + 1) - a z (N + j)
  let C : ℝ := 1 / (‖t‖ / 4) ^ (N + 1)
  have hb (j) (z) (hz : z ∈ U) : ‖G j z‖ ≤ C * (4/5)^j := by
    induction j with
    | zero =>
      have he := (hsmall 1 z hz).1
      have hzz : ‖t‖/4 ≤ ‖z‖/2 := by linarith [(hU z hz).1.1]
      simp only [G, Nat.add_zero, pow_zero, mul_one, a_step (norm_pos_iff.mp (hpos z hz)),
        norm_div, norm_pow, norm_ofNat, C]
      calc
        _ ≤ 1 / (‖z‖/2)^(N + 1) := by
          gcongr
          nlinarith [norm_nonneg (e z (N + 1))]
        _ ≤ _ := by gcongr
    | succ j ih =>
      have he := (hsmall (j + 1) z hz).1
      calc
        ‖G (j + 1) z‖ ≤ (4/5) * ‖G j z‖ :=
          a_step_bound (hpos z hz) (hU z hz).1.2 (N + j) he
        _ ≤ (4/5) * (C * (4/5)^j) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have hsum : Summable (fun j : ℕ => C * (4/5 : ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hA (j : ℕ) : DifferentiableOn ℂ (fun z => a z (N + j)) U := by
    intro z hz
    have hd := (hsmall j z hz).2
    have hlambda : DifferentiableAt ℂ (fun w : ℂ => w/2) z :=
      differentiableAt_id.div_const (2 : ℂ)
    exact ((differentiableAt_const (1 : ℂ)).sub hd |>.div (hlambda.pow _)
      (pow_ne_zero _ (hden z hz))).differentiableWithinAt
  have hG (j) : DifferentiableOn ℂ (G j) U := (hA (j + 1)).sub (hA j)
  let A (z : ℂ) := a z N + ∑' j, G j z
  have hAd : DifferentiableOn ℂ A U := by
    have ha := hA 0
    simp only [Nat.add_zero] at ha
    exact ha.add (Complex.differentiableOn_tsum_of_summable_norm hsum hG hUo hb)
  have hlim (z) (hz : z ∈ U) :
      Tendsto (fun k => ((q z k)⁻¹ - 1) / (z/2)^k) atTop (𝓝 (A z)) := by
    have hs : Summable (fun j => G j z) := hsum.of_norm_bounded (fun j => hb j z hz)
    have ha : Tendsto (a z) atTop (𝓝 (A z)) := by
      apply (tendsto_add_atTop_iff_nat N).mp
      refine (tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat).congr (fun j => ?_)
      change a z N + (∑ k ∈ Finset.range j, (a z (N + (k + 1)) - a z (N + k))) = _
      rw [Finset.sum_range_sub (fun k => a z (N + k))]
      simp only [Nat.add_zero, Nat.add_comm j N]
      abel
    have hlambda : ‖z/2‖ < 1 := by
      rw [norm_div, norm_ofNat]
      linarith [(hU z hz).1.2]
    have he : Tendsto (e z) atTop (𝓝 0) := by
      have hp := ha.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlambda)
      simp only [mul_zero] at hp
      refine hp.congr (fun j => ?_)
      exact div_mul_cancel₀ _ (pow_ne_zero _ (hden z hz))
    have hq : Tendsto (q z) atTop (𝓝 1) := by
      have hh : Tendsto (fun k => (1 : ℂ) - e z k) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub he
      simpa only [e, sub_sub_cancel, sub_zero] using hh
    have hp := ha.mul (hq.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0))
    simp only [inv_one, mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [hq.eventually_ne (one_ne_zero : (1 : ℂ) ≠ 0)] with j hj
    unfold a e
    field_simp [hj, hden z hz]
  have hagree : A =ᶠ[𝓝 t] B := by
    filter_upwards [hUo.mem_nhds htU] with z hz
    exact (hlim z hz).limUnder_eq.symm
  exact (hAd.analyticAt (hUo.mem_nhds htU)).congr hagree

/-- The normalised limit continues holomorphically at each nonzero, noncritical disk point. -/
theorem continuation {t : ℂ} (ht₀ : 0 < ‖t‖) (ht : ‖t‖ ≤ 1) (hne : t ≠ 1) :
    AnalyticAt ℂ B t := by
  have he : Tendsto (fun n => ‖1 - q t n‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev (1 : ℂ)] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (tends_to_one ht hne))
  obtain ⟨N, hN⟩ := (he.eventually_lt_const (by norm_num : (0 : ℝ) < 1/8)).exists
  exact continuation_of_small ht₀ (ht.trans_lt (by norm_num)) hN (analyticAt_q ht hne N)

end A351509Continuation

namespace A351509Near

open Complex Filter Set
open scoped Topology

open A351509Continuation (q)

private noncomputable def v (t u : ℂ) : ℂ := (1 - t) * (exp (-u) - 1)

private noncomputable def d (t u : ℂ) : ℂ := (log (1 + v t u) + (1 - t) * u) / 2

private noncomputable def u (t : ℂ) : ℕ → ℂ :=
  Nat.rec (log (1 - t) / 2) (fun _ a => (a + log (1 + v t a)) / 2)

private noncomputable def S (t : ℂ) : ℝ := ‖1 - t‖

private noncomputable def U (t : ℂ) : ℝ := (-Real.log (S t) + Real.pi) / 2

private noncomputable def A : ℝ := Real.exp (Real.pi / 2)

private noncomputable def D : ℝ := A ^ 2 + A

private noncomputable def K : ℝ := (8 + Real.pi) / 2

/-- The exponential constant in the logarithmic trap is positive. -/
private theorem A_pos : 0 < A := Real.exp_pos _

/-- The constant bounding the logarithm by a power is positive. -/
private theorem K_pos : 0 < K := by dsimp [K]; linarith [Real.pi_pos]

/-- The defect bound uses a positive constant. -/
private theorem D_pos : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) A_pos

/-- The logarithmic initial value fits in the radius of the invariant disk. -/
private theorem log_initial_bound {t : ℂ} (hs : 0 < S t) (h₁ : S t ≤ 1) :
    ‖u t 0‖ ≤ U t := by
  change ‖log (1 - t) / 2‖ ≤ _
  rw [norm_div, norm_ofNat, U, div_le_div_iff_of_pos_right (by norm_num)]
  calc ‖log (1 - t)‖ ≤ |Real.log (S t)| + |(1 - t).arg| := by
         simpa only [Complex.log_re, Complex.log_im, S] using
           norm_le_abs_re_add_abs_im (log (1 - t))
       _ ≤ -Real.log (S t) + Real.pi := by
         rw [abs_of_nonpos (Real.log_nonpos hs.le h₁)]
         exact add_le_add_right (abs_arg_le_pi _) _

/-- The logarithm's slow divergence can be absorbed by a fixed small inverse power. -/
private theorem U_bound {t : ℂ} (hs : 0 < S t) (h₁ : S t ≤ 1) :
    U t ≤ K * S t ^ (-(1/8) : ℝ) := by
  have h := Real.log_le_rpow_div (inv_nonneg.mpr hs.le) (by norm_num : (0 : ℝ) < 1/8)
  rw [Real.log_inv, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le] at h
  have hpow : 1 ≤ S t ^ (-(1/8) : ℝ) := by
    rw [← Real.rpow_zero (S t)]
    exact Real.rpow_le_rpow_of_exponent_ge hs h₁ (by norm_num)
  rw [U, K, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by norm_num)]
  have hpi := mul_le_mul_of_nonneg_left hpow Real.pi_pos.le
  nlinarith only [h, hpi]

/-- Exponentiating any point in the logarithmic trap has at most square-root growth. -/
private theorem exp_bound {t z : ℂ} (hs : 0 < S t) (hz : ‖z‖ ≤ U t) :
    S t * Real.exp ‖z‖ ≤ A * S t ^ (1/2 : ℝ) := by
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hs.le).trans
  rw [U, add_div, Real.exp_add, show -Real.log (S t) / 2 = Real.log (S t) * (-(1/2) : ℝ) by ring,
    ← Real.rpow_def_of_pos hs, ← mul_assoc]
  calc S t * S t ^ (-(1/2) : ℝ) * A = S t ^ (1 + -(1/2) : ℝ) * A := by
          rw [Real.rpow_add hs, Real.rpow_one]
       _ = A * S t ^ (1/2 : ℝ) := by norm_num; ring
       _ ≤ _ := le_rfl

/-- The perturbation inside the logarithm is uniformly small on the trap. -/
private theorem v_bound {t z : ℂ} (hs : 0 < S t) (hz : ‖z‖ ≤ U t) :
    ‖v t z‖ ≤ A * S t ^ (1/2 : ℝ) * ‖z‖ := by
  have h : ‖exp (-z) - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    simpa [Finset.sum_range_succ] using norm_exp_sub_sum_le_norm_mul_exp (-z) 1
  rw [v, norm_mul, ← S]
  calc _ ≤ S t * (‖z‖ * Real.exp ‖z‖) := by gcongr
       _ = (S t * Real.exp ‖z‖) * ‖z‖ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (exp_bound hs hz) (norm_nonneg _)

/-- The quadratic term of the exponential controls both normalisation errors. -/
private theorem exp_error (z : ℂ) : ‖exp (-z) - 1 + z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  simpa [Finset.sum_range_succ, sub_add_eq_sub_sub] using norm_exp_sub_sum_le_norm_mul_exp (-z) 2

/-- Subtracting the linear part leaves a quadratic defect with a square-root factor. -/
private theorem defect_bound {t z : ℂ} (hs : 0 < S t) (h₁ : S t ≤ 1)
    (hz : ‖z‖ ≤ U t) (hv : ‖v t z‖ ≤ 1/2) :
    ‖d t z‖ ≤ D * S t ^ (1/2 : ℝ) * ‖z‖ ^ 2 := by
  have hlog := norm_log_one_add_sub_self_le (hv.trans_lt (by norm_num))
  have hinv : (1 - ‖v t z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hlog' : ‖log (1 + v t z) - v t z‖ ≤ ‖v t z‖ ^ 2 := by
    apply hlog.trans
    exact (div_le_iff₀ (by norm_num)).mpr (mul_le_mul_of_nonneg_left hinv (sq_nonneg _))
  have h₀ : 0 ≤ S t ^ (1/2 : ℝ) := Real.rpow_nonneg hs.le _
  have h₁' : S t ^ (1/2 : ℝ) ≤ 1 := Real.rpow_le_one hs.le h₁ (by norm_num)
  have hr : (S t ^ (1/2 : ℝ)) ^ 2 ≤ S t ^ (1/2 : ℝ) := by nlinarith [sq_nonneg (S t ^ (1/2 : ℝ))]
  have hsplit : log (1 + v t z) + (1 - t) * z =
      (log (1 + v t z) - v t z) + (1 - t) * (exp (-z) - 1 + z) := by
    rw [v]; ring
  rw [d, norm_div, norm_ofNat, hsplit]
  refine (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
  calc _ ≤ ‖v t z‖ ^ 2 + S t * (‖z‖ ^ 2 * Real.exp ‖z‖) :=
          norm_add_le_of_le hlog'
            (by rw [norm_mul, ← S]; exact mul_le_mul_of_nonneg_left (exp_error z) hs.le)
       _ ≤ (A * S t ^ (1/2 : ℝ) * ‖z‖) ^ 2 +
           (A * S t ^ (1/2 : ℝ)) * ‖z‖ ^ 2 := by
         apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) (v_bound hs hz) 2)
         rw [show S t * (‖z‖ ^ 2 * Real.exp ‖z‖) = (S t * Real.exp ‖z‖) * ‖z‖ ^ 2 by ring]
         exact mul_le_mul_of_nonneg_right (exp_bound hs hz) (sq_nonneg ‖z‖)
       _ = A ^ 2 * ‖z‖ ^ 2 * (S t ^ (1/2 : ℝ)) ^ 2 +
           A * S t ^ (1/2 : ℝ) * ‖z‖ ^ 2 := by ring
       _ ≤ A ^ 2 * ‖z‖ ^ 2 * S t ^ (1/2 : ℝ) + A * S t ^ (1/2 : ℝ) * ‖z‖ ^ 2 := by
         exact add_le_add_left (mul_le_mul_of_nonneg_left hr
           (show 0 ≤ A ^ 2 * ‖z‖ ^ 2 by positivity)) _
       _ = _ := by rw [D]; ring

/-- The logarithmic factors are harmless after allowing a quarter-power error. -/
private theorem U_power_bounds {t : ℂ} (hs : 0 < S t) (h₁ : S t ≤ 1) :
    S t ^ (1/2 : ℝ) * U t ≤ K * S t ^ (1/4 : ℝ) ∧
    S t ^ (1/2 : ℝ) * (U t) ^ 2 ≤ K ^ 2 * S t ^ (1/4 : ℝ) := by
  have hU := U_bound hs h₁
  have hU₀ := (norm_nonneg _).trans (log_initial_bound hs h₁)
  constructor
  · calc _ ≤ S t ^ (1/2 : ℝ) * (K * S t ^ (-(1/8) : ℝ)) := by gcongr
         _ = K * S t ^ (3/8 : ℝ) := by
           rw [show (3/8:ℝ) = 1/2 + -(1/8) by norm_num, Real.rpow_add hs]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (Real.rpow_le_rpow_of_exponent_ge hs h₁ (by norm_num)) K_pos.le
  · calc _ ≤ S t ^ (1/2 : ℝ) * (K * S t ^ (-(1/8) : ℝ)) ^ 2 := by gcongr
         _ = _ := by
           rw [mul_pow, ← Real.rpow_mul_natCast hs.le, ← mul_left_comm, ← Real.rpow_add hs]
           norm_num

/-- A small fixed radius makes the logarithmic step a strict uniform contraction. -/
private theorem exists_radius : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10 ∧
    ∀ s : ℝ, 0 < s → s < δ → D * K * s ^ (1/4 : ℝ) ≤ 1/20 := by
  have hc : ContinuousAt (fun s : ℝ => D * K * s ^ (1/4 : ℝ)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
  have hlim : Tendsto (fun s : ℝ => D * K * s ^ (1/4 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0)] using hc.tendsto
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), D * K * s ^ (1/4 : ℝ) < 1/20 :=
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/20 by norm_num))
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨min δ (1/10), lt_min hδ (by norm_num), min_le_right _ _, fun s hs ht => ?_⟩
  exact (hbound (by simpa [Real.dist_eq, abs_of_pos hs] using ht.trans_le (min_le_left δ _))).le

/-- The open wedge on which the principal complex logarithm gives an analytic limit. -/
def nearDomain (δ : ℝ) : Set ℂ := {t | ‖1 - t‖ < δ ∧ -(‖1 - t‖) / 2 < (1 - t).re}

/-- The defining inequalities of the wedge are open conditions. -/
theorem isOpen_nearDomain (δ : ℝ) : IsOpen (nearDomain δ) := by
  apply IsOpen.inter
  · exact isOpen_lt (continuous_const.sub continuous_id).norm continuous_const
  · exact isOpen_lt ((continuous_const.sub continuous_id).norm.neg.div_const _)
      (continuous_re.comp (continuous_const.sub continuous_id))

/-- The wedge avoids the cut of the logarithm at the initial iterate. -/
theorem one_sub_mem_slitPlane {δ : ℝ} {t : ℂ} (ht : t ∈ nearDomain δ) :
    1 - t ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have hw := ht.2
  by_contra! hc
  rw [← Complex.re_add_im (1-t), hc.2, ofReal_zero, zero_mul, add_zero,
    norm_real, Real.norm_eq_abs, abs_of_nonpos hc.1] at hw
  simp only [ofReal_re] at hw
  linarith

/-- On a sufficiently small punctured disk, `t/2` is bounded away from zero and one. -/
private theorem lambda_bounds {t : ℂ} (ht : S t ≤ 1/10) :
    (2/5 : ℝ) ≤ ‖t/2‖ ∧ ‖t/2‖ ≤ 11/20 := by
  have hu := norm_le_insert' t (1 : ℂ)
  have hl := norm_le_insert' (1 : ℂ) t
  simp only [norm_one, norm_sub_rev t (1 : ℂ)] at hu hl
  change ‖1-t‖ ≤ 1/10 at ht
  rw [norm_div, norm_ofNat]
  constructor <;> linarith

/-- The defect per unit displacement is small throughout the logarithmic trap. -/
private theorem trap_factor {t z : ℂ} (hs : 0 < S t) (h₁ : S t ≤ 1)
    (hδ : D * K * S t ^ (1/4 : ℝ) ≤ 1/20) (hz : ‖z‖ ≤ U t) :
    D * S t ^ (1/2 : ℝ) * ‖z‖ ≤ 1/20 := by
  rw [mul_assoc] at hδ ⊢
  apply le_trans _ hδ
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hz
    (Real.rpow_nonneg hs.le _)).trans (U_power_bounds hs h₁).1) D_pos.le
/-- On the trap the perturbation stays within the half disk of convergence of log. -/
private theorem v_small {t z : ℂ} (hs : 0 < S t) (h₁ : S t ≤ 1)
    (hδ : D * K * S t ^ (1/4 : ℝ) ≤ 1/20) (hz : ‖z‖ ≤ U t) :
    ‖v t z‖ ≤ 1/2 := by
  calc _ ≤ A * S t ^ (1/2 : ℝ) * ‖z‖ := v_bound hs hz
       _ ≤ D * S t ^ (1/2 : ℝ) * ‖z‖ := by gcongr; exact le_add_of_nonneg_left (sq_nonneg A)
       _ ≤ 1/20 := trap_factor hs h₁ hδ hz
       _ ≤ _ := by norm_num

/-- The log recurrence split into its linear part and the quadratic defect. -/
private theorem u_step (t : ℂ) (k : ℕ) : u t (k+1) = (t/2) * u t k + d t (u t k) := by
  change (u t k + log (1 + v t (u t k))) / 2 = _
  rw [d]; ring

/-- The logarithmic iterates contract at the parameter-independent ratio `3/5`. -/
private theorem u_bound {t : ℂ} (hs : 0 < S t) (ht : S t ≤ 1/10)
    (hδ : D * K * S t ^ (1/4 : ℝ) ≤ 1/20) (k : ℕ) :
    ‖u t k‖ ≤ U t * (3/5 : ℝ) ^ k := by
  have h₁ : S t ≤ 1 := ht.trans (by norm_num)
  have hU := (norm_nonneg _).trans (log_initial_bound hs h₁)
  induction k with
  | zero => simpa using log_initial_bound hs h₁
  | succ k ih =>
    have hu : ‖u t k‖ ≤ U t := ih.trans
      (mul_le_of_le_one_right hU (pow_le_one₀ (by norm_num) (by norm_num)))
    have hh := trap_factor hs h₁ hδ hu
    rw [u_step, pow_succ, ← mul_assoc]
    calc _ ≤ ‖t/2‖ * ‖u t k‖ + D * S t ^ (1/2 : ℝ) * ‖u t k‖ ^ 2 :=
            norm_add_le_of_le (norm_mul _ _).le (defect_bound hs h₁ hu (v_small hs h₁ hδ hu))
         _ = (‖t/2‖ + D * S t ^ (1/2 : ℝ) * ‖u t k‖) * ‖u t k‖ := by ring
         _ ≤ (3/5 : ℝ) * (U t * (3/5 : ℝ) ^ k) :=
           mul_le_mul (by linarith [(lambda_bounds ht).2]) ih (norm_nonneg _) (by norm_num)
         _ = _ := mul_comm _ _

/-- The contraction keeps every logarithmic iterate in the initial trap. -/
private theorem u_in_trap {t : ℂ} (hs : 0 < S t) (ht : S t ≤ 1/10)
    (hδ : D * K * S t ^ (1/4 : ℝ) ≤ 1/20) (k : ℕ) : ‖u t k‖ ≤ U t := by
  have hU := (norm_nonneg _).trans (log_initial_bound hs (ht.trans (by norm_num)))
  exact (u_bound hs ht hδ k).trans
    (mul_le_of_le_one_right hU (pow_le_one₀ (by norm_num) (by norm_num)))

/-- The perturbation lies in the open right half-plane. -/
private theorem v_re_pos {t z : ℂ} (hv : ‖v t z‖ ≤ 1/2) : 0 < (1 + v t z).re := by
  have h := (abs_le.mp (abs_re_le_norm (v t z))).1
  simp only [add_re, one_re]
  linarith

/-- The logarithmic construction stays on the principal square-root branch. -/
private theorem q_eq_exp {t : ℂ} (hs : 0 < S t) (ht : S t ≤ 1/10)
    (hδ : D * K * S t ^ (1/4 : ℝ) ≤ 1/20) (k : ℕ) :
    q t (k+1) = exp (u t k) := by
  have h₁ : S t ≤ 1 := ht.trans (by norm_num)
  have hv (j : ℕ) : ‖v t (u t j)‖ ≤ 1/2 :=
    v_small hs h₁ hδ (u_in_trap hs ht hδ j)
  have himstep (j : ℕ) (hj : |(u t j).im| ≤ Real.pi/2) :
      |(u t (j+1)).im| < Real.pi/2 := by
    have hb : |(log (1 + v t (u t j))).im| < Real.pi/2 := by
      rw [log_im, abs_arg_lt_pi_div_two_iff]
      exact Or.inl (v_re_pos (hv j))
    change |((u t j + log (1 + v t (u t j))) / 2).im| < _
    rw [div_ofNat_im, add_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      div_lt_iff₀ (by norm_num)]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have him : ∀ j, |(u t j).im| ≤ Real.pi/2 := by
    intro j
    induction j with
    | zero =>
        change |(log (1 - t) / 2).im| ≤ _
        rw [div_ofNat_im, log_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_arg_le_pi _) (by norm_num)
    | succ j ih => exact (himstep j ih).le
  induction k with
  | zero =>
      change (1 + t * (0 - 1)) ^ ((1 : ℂ)/2) = exp (log (1 - t) / 2)
      rw [show 1 + t * (0 - 1) = 1 - t by ring, cpow_def_of_ne_zero (norm_pos_iff.mp hs),
        div_eq_mul_inv, one_mul, ← div_eq_mul_inv]
  | succ k ih =>
      have hv₀ : 1 + v t (u t k) ≠ 0 :=
        slitPlane_ne_zero (mem_slitPlane_iff.mpr (Or.inl (v_re_pos (hv k))))
      have hexp : exp (u t (k+1) * 2) = 1 + t * (exp (u t k) - 1) := by
        change exp ((u t k + log (1 + v t (u t k))) / 2 * 2) = _
        rw [div_mul_cancel₀ _ (by norm_num), exp_add, exp_log hv₀, v]
        rw [exp_neg]
        field_simp
        ring
      have hm : (u t (k+1) * 2).im = (u t (k+1)).im * 2 := by
        simp [mul_im]
      have hh := abs_lt.mp (himstep k (him k))
      have hlog : log (exp (u t (k+1) * 2)) = u t (k+1) * 2 :=
        log_exp (by rw [hm]; linarith [hh.1]) (by rw [hm]; linarith [hh.2])
      change (1 + t * (q t (k+1) - 1)) ^ ((1 : ℂ)/2) = exp (u t (k+1))
      rw [ih, ← hexp, cpow_def_of_ne_zero (exp_ne_zero _), hlog]
      congr 1
      ring

/-- A common geometric majorant for the quadratic term after normalisation. -/
private theorem normal_square_bound {t : ℂ} (hs : 0 < S t) (ht : S t ≤ 1/10)
    (hδ : D * K * S t ^ (1/4 : ℝ) ≤ 1/20) (k : ℕ) :
    ‖u t k‖ ^ 2 / ‖t/2‖ ^ (k+2) ≤ (25/4 : ℝ) * (U t)^2 * (9/10 : ℝ)^k := by
  have hhalf := (lambda_bounds ht).1
  calc _ ≤ (U t * (3/5 : ℝ)^k)^2 / (2/5 : ℝ)^(k+2) := by
         apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (u_bound hs ht hδ k) 2)
           (by positivity) (pow_le_pow_left₀ (by norm_num) hhalf _)
       _ = (U t)^2 / (2/5 : ℝ)^2 * (((3/5 : ℝ)^2 / (2/5 : ℝ))^k) := by
         rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, pow_add,
           div_pow ((3/5 : ℝ)^2) (2/5 : ℝ) k, div_mul_div_comm,
           mul_comm ((2/5 : ℝ)^k) ((2/5 : ℝ)^2)]
       _ = _ := by norm_num; ring

private noncomputable def term (t : ℂ) (k : ℕ) : ℂ := d t (u t k) / (t/2)^(k+2)

private noncomputable def B (t : ℂ) : ℂ := -(log (1-t) / t) - ∑' k, term t k

private noncomputable def M : ℝ := (25/4 : ℝ) * D * K^2

/-- The geometric majorant has a nonnegative coefficient. -/
private theorem M_nonneg : 0 ≤ M :=
  mul_nonneg (mul_nonneg (by norm_num) D_pos.le) (sq_nonneg _)

/-- The summands that correct the leading logarithm carry the desired quarter power. -/
private theorem term_bound {t : ℂ} (hs : 0 < S t) (ht : S t ≤ 1/10)
    (hδ : D * K * S t ^ (1/4 : ℝ) ≤ 1/20) (k : ℕ) :
    ‖term t k‖ ≤ M * S t ^ (1/4 : ℝ) * (9/10 : ℝ)^k := by
  have h₁ : S t ≤ 1 := ht.trans (by norm_num)
  have hu := u_in_trap hs ht hδ k
  have hD : 0 ≤ D * S t ^ (1/2 : ℝ) := mul_nonneg D_pos.le (Real.rpow_nonneg hs.le _)
  rw [term, norm_div, norm_pow]
  calc _ ≤ D * S t ^ (1/2 : ℝ) * ‖u t k‖ ^ 2 / ‖t/2‖^(k+2) :=
          div_le_div_of_nonneg_right (defect_bound hs h₁ hu (v_small hs h₁ hδ hu)) (by positivity)
       _ ≤ (D * S t ^ (1/2 : ℝ)) * ((25/4 : ℝ) * (U t)^2 * (9/10 : ℝ)^k) := by
         rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (normal_square_bound hs ht hδ k) hD
       _ = ((25/4 : ℝ) * D * (9/10 : ℝ)^k) * (S t ^ (1/2 : ℝ) * (U t)^2) := by ring
       _ ≤ ((25/4 : ℝ) * D * (9/10 : ℝ)^k) * (K^2 * S t ^ (1/4 : ℝ)) :=
         mul_le_mul_of_nonneg_left (U_power_bounds hs h₁).2
           (mul_nonneg (mul_nonneg (by norm_num) D_pos.le) (by positivity))
       _ = _ := by rw [M]; ring

/-- Telescope the normalised logarithmic recurrence. -/
private theorem telescope {t : ℂ} (h : t ≠ 0) (k : ℕ) :
    u t k / (t/2)^(k+1) = log (1-t) / t + ∑ j ∈ Finset.range k, term t j := by
  have hl : t / 2 ≠ 0 := div_ne_zero h (by norm_num)
  induction k with
  | zero =>
    simp only [u, Nat.rec_zero, zero_add, pow_one, Finset.range_zero, Finset.sum_empty, add_zero]
    field_simp
  | succ k ih =>
    rw [u_step, Finset.sum_range_succ, ← add_assoc, ← ih, term, add_div]
    congr 1
    rw [pow_succ (t/2) (k+1)]
    field_simp

/-- The normalised reciprocal iterates converge to the logarithm plus correction series. -/
private theorem tendsto_B {t : ℂ} (hs : 0 < S t) (ht : S t ≤ 1/10)
    (hδ : D * K * S t ^ (1/4 : ℝ) ≤ 1/20) :
    Tendsto (fun k : ℕ => ((q t k)⁻¹ - 1) / (t/2)^k) atTop (𝓝 (B t)) := by
  have hpos : 0 < ‖t/2‖ := (by norm_num : (0:ℝ) < 2/5).trans_le (lambda_bounds ht).1
  have ht₀ : t ≠ 0 := by rintro rfl; simp at hpos
  have hsum : Summable (term t) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num) |>.mul_left
      (M * S t ^ (1/4 : ℝ))) (term_bound hs ht hδ)
  have hnorm : Tendsto (fun k : ℕ => -(u t k / (t/2)^(k+1))) atTop (𝓝 (B t)) := by
    have hs' := ((tendsto_const_nhds (x := log (1-t) / t)).add hsum.hasSum.tendsto_sum_nat).neg
    have he : -(log (1-t) / t + ∑' k, term t k) = B t := by rw [B]; ring
    rw [he] at hs'
    exact hs'.congr (fun k => congrArg Neg.neg (telescope ht₀ k).symm)
  have hu : Tendsto (fun k => -u t k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_neg]
    apply squeeze_zero (fun _ => norm_nonneg _) (u_bound hs ht hδ)
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num)).const_mul (U t)
  have hsec := (continuousAt_dslope_same.mpr (differentiableAt_exp (x := 0))).tendsto.comp hu
  rw [dslope_same, Complex.deriv_exp, exp_zero] at hsec
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (show Tendsto _ _ (𝓝 (B t)) by simpa only [mul_one] using hnorm.mul hsec).congr ?_
  intro k
  have h := sub_smul_dslope exp 0 (-u t k)
  simp only [sub_zero, smul_eq_mul, exp_zero] at h
  change -(u t k / (t/2)^(k+1)) * dslope exp 0 (-u t k) = _
  rw [q_eq_exp hs ht hδ, ← exp_neg, ← h]
  ring

/-- The leading term and the summed correction leave a quarter-power remainder. -/
private theorem B_bound {t : ℂ} (hs : 0 < S t) (ht : S t ≤ 1/10)
    (hδ : D * K * S t ^ (1/4 : ℝ) ≤ 1/20) :
    ‖B t + log (1-t)‖ ≤ ((5/2 : ℝ) * K + 10 * M) * S t ^ (1/4 : ℝ) := by
  let c := M * S t ^ (1/4 : ℝ)
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)
  have hsum : Summable (fun k => ‖term t k‖) :=
    (hg.mul_left c).of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound hs ht hδ)
  have ht' : (4/5 : ℝ) ≤ ‖t‖ := by
    have h := (lambda_bounds ht).1
    rw [norm_div, norm_ofNat] at h
    linarith
  have ht₀ : t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) ht')
  have h₁ : S t ≤ 1 := ht.trans (by norm_num)
  have hU := (norm_nonneg _).trans (log_initial_bound hs h₁)
  have hlog : ‖log (1-t)‖ ≤ 2 * U t := by
    have h := log_initial_bound hs h₁
    change ‖log (1-t) / 2‖ ≤ U t at h
    rw [norm_div, norm_ofNat] at h
    linarith
  have hleading : ‖log (1-t) * (t-1) / t‖ ≤ (5/2 : ℝ) * K * S t ^ (1/4 : ℝ) := by
    rw [norm_div, norm_mul, norm_sub_rev t (1:ℂ), ← S]
    have hS : S t ≤ S t ^ (1/2 : ℝ) := by
      calc _ = S t ^ (1:ℝ) := (Real.rpow_one _).symm
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hs h₁ (by norm_num)
    calc _ ≤ (2 * U t) * S t / (4/5 : ℝ) := by
            apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hlog hs.le)
              (by norm_num) ht'
         _ ≤ (5/2 : ℝ) * (S t ^ (1/2 : ℝ) * U t) := by
           rw [show (2 * U t) * S t / (4/5 : ℝ) = (5/2) * (S t * U t) by ring]
           exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS hU) (by norm_num)
         _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (U_power_bounds hs h₁).1
                        (by norm_num)
  have htseries : ‖∑' k, term t k‖ ≤ 10*c := by
    calc _ ≤ ∑' k, ‖term t k‖ := norm_tsum_le_tsum_norm hsum
         _ ≤ ∑' k, c * (9/10 : ℝ)^k := hsum.tsum_le_tsum (term_bound hs ht hδ) (hg.mul_left c)
         _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                     norm_num
                     ring
  have hrewrite : B t + log (1-t) = log (1-t) * (t-1) / t - ∑' k, term t k := by
    rw [B]; field_simp; ring
  rw [hrewrite]
  exact (norm_sub_le _ _).trans ((add_le_add hleading htseries).trans_eq (by dsimp [c]; ring))

/-- The normalised limit is holomorphic on a dented neighbourhood and has the stated bound. -/
theorem near_critical : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∃ f : ℂ → ℂ,
    DifferentiableOn ℂ f (nearDomain δ) ∧ ∀ t ∈ nearDomain δ,
      Tendsto (fun k : ℕ => ((q t k)⁻¹-1)/(t/2)^k) atTop (𝓝 (f t)) ∧
      ‖f t + log (1-t)‖ ≤ C * ‖1-t‖ ^ (1/4 : ℝ) := by
  obtain ⟨δ, hδ, hsmall, htr⟩ := exists_radius
  have hb {t : ℂ} (ht : t ∈ nearDomain δ) :
      0 < S t ∧ S t ≤ 1/10 ∧ D * K * S t ^ (1/4 : ℝ) ≤ 1/20 := by
    have h₀ : 0 < S t := norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane ht))
    exact ⟨h₀, (ht.1.trans_le hsmall).le, htr (S t) h₀ ht.1⟩
  have ht₀ {t : ℂ} (ht : t ∈ nearDomain δ) : t ≠ 0 := by
    intro h
    have h' := (hb ht).2.1
    norm_num [h, S] at h'
  have hc : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ)) (nearDomain δ) := differentiableOn_const _
  have hdε : DifferentiableOn ℂ (fun t : ℂ => 1-t) (nearDomain δ) := hc.sub differentiableOn_id
  have hcut (k : ℕ) (t : ℂ) (ht : t ∈ nearDomain δ) : 1 + v t (u t k) ∈ slitPlane := by
    obtain ⟨hs, ht, htr⟩ := hb ht
    have h₁ : S t ≤ 1 := ht.trans (by norm_num)
    exact mem_slitPlane_of_norm_lt_one
      ((v_small hs h₁ htr (u_in_trap hs ht htr k)).trans_lt (by norm_num))
  have hdlog (k : ℕ) (hk : DifferentiableOn ℂ (fun t => u t k) (nearDomain δ)) :
      DifferentiableOn ℂ (fun t => log (1 + v t (u t k))) (nearDomain δ) :=
    (hc.add (hdε.mul (hk.neg.cexp.sub hc))).clog (hcut k)
  have hu (k : ℕ) : DifferentiableOn ℂ (fun t => u t k) (nearDomain δ) := by
    induction k with
    | zero => exact (hdε.clog (fun _ => one_sub_mem_slitPlane)).div_const _
    | succ k ih => exact (ih.add (hdlog k ih)).div_const _
  have hterm (k : ℕ) : DifferentiableOn ℂ (fun t => term t k) (nearDomain δ) := by
    refine (((hdlog k (hu k)).add (hdε.mul (hu k))).div_const 2).div
      ((differentiableOn_id.div_const 2).pow (k+2)) ?_
    exact fun t ht => pow_ne_zero _ (div_ne_zero (ht₀ ht) (by norm_num))
  have hseries : DifferentiableOn ℂ (fun t => ∑' k, term t k) (nearDomain δ) := by
    apply differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)).mul_left M)
      hterm (isOpen_nearDomain δ)
    intro k t ht
    obtain ⟨hs, ht, htr⟩ := hb ht
    apply (term_bound hs ht htr k).trans
    have hpow : S t ^ (1/4 : ℝ) ≤ 1 := Real.rpow_le_one hs.le (ht.trans (by norm_num)) (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right M_nonneg hpow) (by positivity)
  refine ⟨δ, (5/2 : ℝ) * K + 10 * M, hδ, ?_, B, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by norm_num) K_pos.le) (mul_nonneg (by norm_num) M_nonneg)
  · exact (((hdε.clog (fun _ => one_sub_mem_slitPlane)).div differentiableOn_id
      (fun _ => ht₀)).neg).sub hseries
  · intro t ht
    obtain ⟨hs, ht, htr⟩ := hb ht
    exact ⟨tendsto_B hs ht htr, B_bound hs ht htr⟩

end A351509Near

namespace A351509Fourier

open Complex Filter MeasureTheory Metric Real Set
open scoped ENNReal FourierTransform NNReal Topology

noncomputable section

/-- Evaluate the radius-`r` circle at the normalised angle `x`. -/
private def radial (r x : ℝ) : ℂ := circleMap 0 r (2 * π * x)

/-- The radial parametrisation has absolute radius as its norm. -/
private lemma radial_norm (r x : ℝ) : ‖radial r x‖ = |r| := norm_circleMap_zero r _

/-- Changing the radius scales the unit circle parametrisation. -/
private lemma radial_mul (r x : ℝ) : radial r x = (r : ℂ) * radial 1 x := by
  simp [radial, circleMap_zero]

/-- The parametrisation is continuous in angle. -/
private lemma radial_cont (r : ℝ) : Continuous (radial r) :=
  (continuous_circleMap 0 r).comp (continuous_const.mul continuous_id)

/-- Distance from one uniformly dominates the distance to the angular endpoints. -/
private lemma radial_dist (r x : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * min x (1 - x) ≤ ‖1 - radial r x‖ := by
  have jordan {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2) : 2 * y ≤ Real.sin (π * y) := by
    have h := Real.mul_le_sin (mul_nonneg pi_pos.le hy)
      (mul_le_mul_of_nonneg_left hy' pi_pos.le |>.trans_eq (by ring))
    rwa [div_mul_eq_mul_div, ← mul_assoc, mul_right_comm,
      mul_div_cancel_right₀ _ pi_ne_zero] at h
  have hsin : 2 * min x (1 - x) ≤ Real.sin (π * x) := by
    rcases le_total x (1 - x) with h | h
    · rw [min_eq_left h]
      exact jordan hx.1.le (by linarith)
    · rw [min_eq_right h, show π * x = π - π * (1 - x) by ring, Real.sin_pi_sub]
      exact jordan (sub_nonneg.mpr hx.2.le) (by linarith)
  have hangle : ‖1 - radial 1 x‖ = |2 * Real.sin (π * x)| := by
    rw [norm_sub_rev]
    simpa only [radial, circleMap_zero, ofReal_one, one_mul, mul_comm _ I, Real.norm_eq_abs,
      show 2 * π * x / 2 = π * x by ring] using norm_exp_I_mul_ofReal_sub_one (2 * π * x)
  have hreverse : 1 - r ≤ ‖1 - radial r x‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (radial r x)
    rw [norm_one, radial_norm, abs_of_nonneg hr.1] at h
    exact h
  have hdiff : ‖radial r x - radial 1 x‖ = 1 - r := by
    rw [radial_mul r, ← sub_one_mul, norm_mul, radial_norm, abs_one, mul_one]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
  have htri : ‖1 - radial 1 x‖ ≤ ‖1 - radial r x‖ + ‖radial r x - radial 1 x‖ := by
    simpa only [dist_eq_norm] using dist_triangle (1 : ℂ) (radial r x) (radial 1 x)
  rw [hangle, hdiff] at htri
  linarith [le_abs_self (2 * Real.sin (π * x))]

/-- An interior angle never evaluates to one for radii at most one. -/
private lemma radial_ne_one {r x : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : radial r x ≠ 1 := by
  intro e
  have h := radial_dist r x hr hx
  rw [e, sub_self, norm_zero] at h
  exact (not_le_of_gt (mul_pos two_pos (lt_min hx.1 (sub_pos.mpr hx.2)))) h

/-- A convergent punctured power series extends across zero at its constant coefficient. -/
private lemma hasSeriesAt_of_punctured {E : ℂ → ℂ} {a : ℕ → ℂ}
    (hE : E 0 = a 0)
    (ha : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1/8 → HasSum (fun n => a n * z ^ n) (E z)) :
    HasFPowerSeriesAt E (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hr : (↑(1 / 16 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_tendsto
    have hs := (ha (1 / 16) (by norm_num [norm_div]) (by norm_num [norm_div])).summable
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_div,
      mul_comm] using hs.tendsto_atTop_zero.norm
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hr)
  apply hp.hasFPowerSeriesAt.congr
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ) < 1/8)] with z hz
  change FormalMultilinearSeries.ofScalarsSum a z = E z
  by_cases hz' : z = 0
  · simp [hz', hE, FormalMultilinearSeries.ofScalarsSum_zero]
  · simpa [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using
      (ha z (norm_pos_iff.mpr hz') (by simpa [mem_ball, dist_zero_right] using hz)).tsum_eq

/-- Mathlib's real Fourier character at frequency `n`. -/
private def carrier (n : ℕ) (x : ℝ) : ℂ := Complex.exp (↑(-2 * π * x * (n : ℝ)) * I)

/-- The Fourier character has unit modulus. -/
private lemma carrier_norm (n : ℕ) (x : ℝ) : ‖carrier n x‖ = 1 :=
  norm_exp_ofReal_mul_I _

/-- Multiplying by the Fourier character removes the angular power. -/
private lemma carrier_mul_pow (n : ℕ) (r x : ℝ) :
    carrier n x * radial r x ^ n = (r : ℂ) ^ n := by
  simp only [radial, carrier, circleMap_zero, mul_pow, ← Complex.exp_nat_mul]
  rw [mul_left_comm, ← Complex.exp_add, show
    (↑(-2 * π * x * (n : ℝ)) : ℂ) * I + n * (↑(2 * π * x) * I) = 0 by push_cast; ring,
    Complex.exp_zero, mul_one]

/-- Cauchy's derivative formula computes the radial Fourier coefficient. -/
private lemma radial_coefficient {E : ℂ → ℂ} (hE : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → AnalyticAt ℂ E z)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (k : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, carrier (k+1) x * (radial r x * deriv E (radial r x))) =
      (r : ℂ) ^ (k+1) * (iteratedDeriv (k+1) E 0 / k.factorial) := by
  let f := fun z : ℂ => (z ^ k)⁻¹ * deriv E z
  have hav : (∫ x in (0 : ℝ)..1, f (radial r x)) = Real.circleAverage f 0 r := by
    simpa only [Real.circleAverage, radial, mul_zero, mul_one] using
      intervalIntegral.integral_comp_mul_left
      (a := 0) (b := 1) (f := fun θ => f (circleMap 0 r θ)) (c := 2 * π) (by positivity)
  have hpoint (x : ℝ) : carrier (k+1) x * (radial r x * deriv E (radial r x)) =
      (r : ℂ) ^ (k+1) * f (radial r x) := by
    have hz : radial r x ≠ 0 := circleMap_ne_center hr.ne'
    have hh := carrier_mul_pow (k+1) r x
    rw [pow_succ] at hh
    dsimp [f]
    rw [← hh, ← mul_assoc, mul_assoc (carrier (k+1) x)]
    field_simp
  have hdiff : DifferentiableOn ℂ (deriv E) (closedBall 0 r) := by
    intro z hz
    have hzr : ‖z‖ < 1 := (mem_closedBall_zero_iff.mp hz).trans_lt hr'
    have hne : z ≠ 1 := by
      intro h
      simp [h] at hzr
    exact (hE z hzr.le hne).deriv.differentiableAt.differentiableWithinAt
  have hC := hdiff.circleIntegral_one_div_sub_center_pow_smul hr k
  simp only [sub_zero, one_div, smul_eq_mul, ← iteratedDeriv_succ'] at hC
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp_rw [hpoint]
  change (∫ x in (0 : ℝ)..1, (r : ℂ) ^ (k+1) • f (radial r x)) =
    (r : ℂ) ^ (k+1) • (iteratedDeriv (k+1) E 0 / k.factorial)
  rw [intervalIntegral.integral_smul, hav, Real.circleAverage_eq_circleIntegral hr.ne']
  have heq : (∮ z in C(0, r), (z - 0)⁻¹ • f z) =
      ∮ z in C(0, r), (z ^ (k + 1))⁻¹ * deriv E z := by
    apply circleIntegral.integral_congr hr.le
    intro z _
    simp [f, pow_succ, mul_comm, mul_left_comm]
  rw [heq, hC]
  simp only [smul_eq_mul]
  congr 1
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero,
    one_mul]

/-- A holomorphic remainder with a subcritical derivative bound has the H2 trace. -/
private theorem fourier_of_log_remainder (E : ℂ → ℂ) (b : ℕ → ℂ)
    (hE : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → AnalyticAt ℂ E z)
    (htaylor : ∀ n : ℕ, iteratedDeriv n E 0 / n.factorial = b n - (n : ℂ)⁻¹)
    (hbound : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 →
      ‖deriv E z‖ ≤ C * ‖1-z‖ ^ (-3/4 : ℝ)) :
    ∃ g : ℝ → ℂ, Integrable g ∧ ∀ n : ℕ, 0 < n → (𝓕 g) (n : ℝ) = (n : ℂ) * b n - 1 := by
  let J := Ioo (0 : ℝ) 1
  let f := fun r x : ℝ => radial r x * deriv E (radial r x)
  obtain ⟨C, hC⟩ := hbound
  let M := fun x : ℝ => |C| * (x ^ (-3/4 : ℝ) + (1-x) ^ (-3/4 : ℝ))
  have hM : IntegrableOn M J := by
    have h := intervalIntegral.intervalIntegrable_rpow'
      (a := (0:ℝ)) (b := 1) (r := -3/4) (by norm_num)
    have h' := h.comp_sub_left 1
    simp only [sub_self, sub_zero] at h'
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (h.add h'.symm).const_mul _
  have hnorm {r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ J) : ‖f r x‖ ≤ M x := by
    have hrad : ‖radial r x‖ ≤ 1 := by rw [radial_norm, abs_of_nonneg hr.1]; exact hr.2
    have hmin : 0 < min x (1-x) := lt_min hx.1 (sub_pos.mpr hx.2)
    have hpow : ‖1 - radial r x‖ ^ (-3/4 : ℝ) ≤
        x ^ (-3/4 : ℝ) + (1-x) ^ (-3/4 : ℝ) := by
      refine (Real.rpow_le_rpow_of_nonpos hmin ?_ (by norm_num : (-3/4:ℝ) ≤ 0)).trans ?_
      · linarith [radial_dist r x hr hx]
      · rcases le_total x (1-x) with h | h
        · rw [min_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
        · rw [min_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg hx.1.le _)
    calc
      ‖f r x‖ ≤ ‖deriv E (radial r x)‖ := by
        dsimp [f]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hrad
      _ ≤ C * ‖1 - radial r x‖ ^ (-3/4 : ℝ) :=
        hC _ hrad (radial_ne_one hr hx)
      _ ≤ M x := mul_le_mul (le_abs_self C) hpow (by positivity) (abs_nonneg _)
  have hcont {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : ContinuousOn (f r) J := by
    refine (radial_cont r).continuousOn.mul ?_
    intro x hx
    have hrad : ‖radial r x‖ ≤ 1 := by rw [radial_norm, abs_of_nonneg hr.1]; exact hr.2
    exact (hE _ hrad (radial_ne_one hr hx)).deriv.continuousAt.comp
      ((radial_cont r).continuousAt) |>.continuousWithinAt
  have hj : ∀ᵐ x ∂(volume.restrict J), x ∈ J := ae_restrict_mem measurableSet_Ioo
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hint {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : IntegrableOn (f r) J :=
    hM.mono' ((hcont hr).aestronglyMeasurable measurableSet_Ioo) (hj.mono fun x hx => hnorm hr hx)
  have hL1 : Tendsto (fun r => ∫ x in J, ‖f r x - f 1 x‖) (𝓝[J] 1) (𝓝 0) := by
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[J] 1) (F := fun r x => ‖f r x - f 1 x‖) (f := fun _ => 0)
      (μ := volume.restrict J) (fun x => M x + M x) ?_ ?_ (hM.add hM) ?_
    · simpa using h
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((hint ⟨hr.1.le, hr.2.le⟩).aestronglyMeasurable.sub
        (hint hone).aestronglyMeasurable).norm
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [hj] with x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (hnorm ⟨hr.1.le, hr.2.le⟩ hx) (hnorm hone hx))
    · filter_upwards [hj] with x hx
      have hr1 : ContinuousAt (fun r : ℝ => radial r x) 1 := by
        simp only [radial, circleMap_zero]
        fun_prop
      have ha := hE (radial 1 x) (by rw [radial_norm, abs_one]) (radial_ne_one hone hx)
      have hf : ContinuousAt (fun r => f r x) 1 :=
        hr1.mul (ha.deriv.continuousAt.comp (f := fun r : ℝ => radial r x) hr1)
      exact tendsto_iff_norm_sub_tendsto_zero.mp (hf.continuousWithinAt (s := J))
  refine ⟨J.indicator (f 1), (integrable_indicator_iff measurableSet_Ioo).2 (hint hone), ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let F := fun r x : ℝ => carrier (k+1) x * f r x
  have hF : Tendsto (fun r => ∫ x in J, F r x) (𝓝[J] 1) (𝓝 (∫ x in J, F 1 x)) := by
    have hFI {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : IntegrableOn (F r) J := by
      have hc : Continuous (carrier (k+1)) := by unfold carrier; fun_prop
      refine hM.mono' ((hc.continuousOn.mul (hcont hr)).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [hj] with x hx
      simpa only [F, norm_mul, carrier_norm, one_mul] using hnorm hr hx
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hL1
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [dist_eq_norm, ← integral_sub (hFI ⟨hr.1.le, hr.2.le⟩) (hFI hone)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [F, ← mul_sub, norm_mul, carrier_norm, one_mul]
  have hLim : Tendsto (fun r => ∫ x in J, F r x) (𝓝[J] 1)
      (𝓝 (iteratedDeriv (k+1) E 0 / k.factorial)) := by
    let c := iteratedDeriv (k+1) E 0 / k.factorial
    have hc : Continuous (fun r : ℝ => (r : ℂ) ^ (k+1) * c) := by fun_prop
    have h' := hc.continuousAt (x := (1:ℝ)) |>.tendsto
    simp only [ofReal_one, one_pow, one_mul] at h'
    apply (h'.mono_left (nhdsWithin_le_nhds (a := 1) (s := J))).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (radial_coefficient hE hr.1 hr.2 k).symm
  have : (𝓝[J] (1 : ℝ)).NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
  have hval := tendsto_nhds_unique hF hLim
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq (x : ℝ) :
      Complex.exp (↑(-2 * π * x * ((k+1 : ℕ) : ℝ)) * I) • J.indicator (f 1) x =
        J.indicator (F 1) x := by
    by_cases hx : x ∈ J <;> simp [hx, F, carrier, smul_eq_mul]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Ioo, hval]
  have hkn : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  calc
    iteratedDeriv (k+1) E 0 / k.factorial =
        ((k+1 : ℕ) : ℂ) * (iteratedDeriv (k+1) E 0 / (k+1).factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      rw [div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ hkn]
    _ = _ := by rw [htaylor, mul_sub, mul_inv_cancel₀ hkn]

/-- A local derivative bound suffices globally, by compactness away from one. -/
private lemma global_derivative_bound {E : ℂ → ℂ}
    (hE : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → AnalyticAt ℂ E z)
    (hbound : ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ‖1-z‖ < δ →
      ‖deriv E z‖ ≤ C * ‖1-z‖ ^ (-3/4 : ℝ)) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 →
      ‖deriv E z‖ ≤ C * ‖1-z‖ ^ (-3/4 : ℝ) := by
  obtain ⟨C, δ, hδ, hC⟩ := hbound
  let K := closedBall (0 : ℂ) 1 ∩ {z : ℂ | δ ≤ ‖1-z‖}
  let W := fun z : ℂ => ‖deriv E z‖ * ‖1-z‖ ^ (3/4 : ℝ)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have hW : ContinuousOn W K := by
    have hw : Continuous (fun z : ℂ => ‖1-z‖ ^ (3/4 : ℝ)) :=
      (show Continuous (fun z : ℂ => ‖1-z‖) by fun_prop).rpow_const
        (fun _ => Or.inr (by norm_num))
    refine ContinuousOn.mul ?_ hw.continuousOn
    intro z hz
    have hzne : z ≠ 1 := by
      intro e
      have : δ ≤ ‖1-z‖ := hz.2
      simp [e, not_le_of_gt hδ] at this
    exact (hE z (mem_closedBall_zero_iff.mp hz.1) hzne).deriv.continuousAt.norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hW
  refine ⟨max C M, fun z hz hne => ?_⟩
  rcases lt_or_ge ‖1-z‖ δ with hs | hs
  · exact (hC z hz hne hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h := hM (mem_image_of_mem W ⟨mem_closedBall_zero_iff.mpr hz, hs⟩)
    have hp : 0 < ‖1-z‖ ^ (3/4 : ℝ) := Real.rpow_pos_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) _
    rw [show (-3/4 : ℝ) = -(3/4) by norm_num, Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv,
      le_div_iff₀ hp]
    exact h.trans (le_max_right _ _)

/-- The punctured analytic continuation and a local derivative bound give the H2 trace. -/
theorem a351509_fourier_of_punctured_log_remainder (B : ℂ → ℂ) (b : ℕ → ℂ)
    (hE : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → z ≠ 0 →
      AnalyticAt ℂ (fun w => B w + Complex.log (1-w)) z)
    (hb : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1/8 → HasSum (fun n => b n * z ^ n) (B z))
    (hbound : ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → z ≠ 0 → ‖1-z‖ < δ →
      ‖deriv (fun w => B w + Complex.log (1-w)) z‖ ≤ C * ‖1-z‖ ^ (-3/4 : ℝ)) :
    ∃ g : ℝ → ℂ, Integrable g ∧ ∀ n : ℕ, 0 < n → (𝓕 g) (n : ℝ) = (n : ℂ) * b n - 1 := by
  let E₀ := fun w => B w + Complex.log (1-w)
  let E := fun w => if w = 0 then b 0 else E₀ w
  let a := fun n : ℕ => b n - (n : ℂ)⁻¹
  have ha : HasFPowerSeriesAt E (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    apply hasSeriesAt_of_punctured (by simp [E, a])
    intro z hz hzs
    have h := (hb z hz hzs).sub (Complex.hasSum_taylorSeries_neg_log
      (hzs.trans (by norm_num)))
    have heq : (fun n => a n * z ^ n) = fun n => b n * z ^ n - z ^ n / (n : ℂ) := by
      funext n
      dsimp [a]
      rw [div_eq_mul_inv]
      ring
    rw [heq]
    simpa only [E, E₀, if_neg (norm_pos_iff.mp hz), sub_neg_eq_add] using h
  have htaylor := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (ha.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries ha))
  have heq {z : ℂ} (hz : z ≠ 0) : E₀ =ᶠ[𝓝 z] E := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    simp [E, hw]
  have han : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → AnalyticAt ℂ E z := by
    intro z hz h1
    obtain rfl | h0 := eq_or_ne z 0
    · exact ha.analyticAt
    · exact (hE z hz h1 h0).congr (heq h0)
  apply fourier_of_log_remainder E b han htaylor (global_derivative_bound han ?_)
  obtain ⟨C, δ, hδ, hC⟩ := hbound
  refine ⟨C, min δ 1, lt_min hδ zero_lt_one, fun z hz h1 hs => ?_⟩
  have h0 : z ≠ 0 := by
    intro e
    have h := hs.trans_le (min_le_right δ 1)
    simp [e] at h
  rw [← (heq h0).deriv_eq]
  exact hC z hz h1 h0 (hs.trans_le (min_le_left δ 1))

end
end A351509Fourier

namespace A351509Boundary

open Set Metric

open A351509Near (nearDomain)

/-- A positive-order remainder on the dent gives an integrable derivative exponent. -/
theorem derivative_bound (E : ℂ → ℂ) {δ C : ℝ} (hC : 0 ≤ C)
    (ha : DifferentiableOn ℂ E (nearDomain δ))
    (hb : ∀ z ∈ nearDomain δ, ‖E z‖ ≤ C * ‖1-z‖ ^ (1/4 : ℝ))
    {t : ℂ} (ht : ‖t‖ ≤ 1) (hnt : t ≠ 1) (hnear : ‖1-t‖ < δ/2) :
    ‖deriv E t‖ ≤ (8*C) * ‖1-t‖ ^ (-3/4 : ℝ) := by
  let s := ‖(1 : ℂ) - t‖
  have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hnt.symm)
  have hr : 0 < s/4 := by positivity
  have geom (z : ℂ) (hz : z ∈ closedBall t (s/4)) :
      z ∈ nearDomain δ ∧ ‖1-z‖ ≤ 2*s := by
    have hz' : ‖z-t‖ ≤ s/4 := by simpa [dist_eq_norm] using hz
    have htz : ‖t-z‖ ≤ s/4 := by simpa [norm_sub_rev] using hz'
    have hu : ‖(1 : ℂ)-z‖ ≤ s + s/4 :=
      (norm_sub_le_norm_sub_add_norm_sub 1 t z).trans (add_le_add_right htz s)
    have hl : s ≤ ‖(1 : ℂ)-z‖ + s/4 :=
      (norm_sub_le_norm_sub_add_norm_sub 1 z t).trans (add_le_add_right hz' _)
    have htr : t.re ≤ 1 := (Complex.re_le_norm t).trans ht
    have hzr : (z-t).re ≤ s/4 := (Complex.re_le_norm _).trans hz'
    have hlr : -(s/4) ≤ ((1 : ℂ)-z).re := by
      simp only [Complex.sub_re, Complex.one_re] at hzr ⊢
      linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change s < δ/2 at hnear
      linarith
    · linarith
    · linarith
  have hd : DiffContOnCl ℂ E (ball t (s/4)) :=
    ha.diffContOnCl_ball (fun z hz => (geom z hz).1)
  have hpow : (2:ℝ) ^ (1/4 : ℝ) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (C := (2*C) * s ^ (1/4 : ℝ))
    (fun z hz => by
      obtain ⟨hdz, hzn⟩ := geom z (sphere_subset_closedBall hz)
      calc
        ‖E z‖ ≤ C * ‖1-z‖ ^ (1/4 : ℝ) := hb z hdz
        _ ≤ C * (2*s) ^ (1/4 : ℝ) := by gcongr
        _ ≤ (2*C) * s ^ (1/4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hs.le]
          rw [← mul_assoc, mul_comm (2:ℝ) C]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
            (Real.rpow_nonneg hs.le (1/4 : ℝ)))
  refine hderiv.trans_eq ?_
  rw [show (-3/4 : ℝ) = 1/4 - 1 by norm_num, Real.rpow_sub hs, Real.rpow_one]
  field_simp
  ring

end A351509Boundary

section

open Filter Set
open scoped Topology FourierTransform

/-- The integrable derivative trace gives every positive Fourier coefficient. -/
theorem OMA.solution : OMA.R_oeis_a351509_R1.H2 := by
  intro b hb
  let F := A351509Continuation.B
  have hsum (t : ℂ) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1/8) :
      HasSum (fun n : ℕ => b n * t ^ n) (F t) := by
    obtain ⟨v, hv, hlim⟩ := hb t ht ht'
    rw [show F t = v from hlim.limUnder_eq]
    exact hv
  refine A351509Fourier.a351509_fourier_of_punctured_log_remainder F b ?_ hsum ?_
  · intro z hz hne h0
    have hF := A351509Continuation.continuation (norm_pos_iff.mpr h0) hz hne
    have hlin : AnalyticAt ℂ (fun w : ℂ => 1 - w) z := analyticAt_const.sub analyticAt_id
    exact hF.add (hlin.clog (A351509Continuation.one_sub_slit hz hne))
  · obtain ⟨δ, C, hδ, hC, f, hf, hnear⟩ := A351509Near.near_critical
    have hF (z : ℂ) (hz : z ∈ A351509Near.nearDomain δ) : F z = f z :=
      (hnear z hz).1.limUnder_eq
    have hdiff : DifferentiableOn ℂ F (A351509Near.nearDomain δ) := hf.congr hF
    have hlin : DifferentiableOn ℂ (fun z : ℂ => 1-z) (A351509Near.nearDomain δ) :=
      (differentiableOn_const (1 : ℂ)).sub differentiableOn_id
    have hlog := hlin.clog fun _ hz => A351509Near.one_sub_mem_slitPlane hz
    refine ⟨8*C, δ/2, by positivity, fun z hz hne _ hdist => ?_⟩
    refine A351509Boundary.derivative_bound _ hC (hdiff.add hlog) ?_ hz hne hdist
    intro w hw
    change ‖F w + Complex.log (1-w)‖ ≤ _
    rw [hF w hw]
    exact (hnear w hw).2

end
