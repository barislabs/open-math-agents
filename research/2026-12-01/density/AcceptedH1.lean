import OMAReductions.R_mse_5133875_R1

/-!
The Newton expansion identifies the polynomial in e with an exponential sum minus
its zero Fourier mode. Poisson summation gives conjugate pairs, with the first
pair yielding the binomial polynomial in π after normalisation. The remaining
modes are bounded by a telescoping cubic majorant.
The Poisson identity is Siegel, Comparing a series to an integral, equations (11)–(12).
-/

open Finset Function Complex Filter Set MeasureTheory Asymptotics OMA.S_mse_5133875
open scoped FourierTransform Topology fwdDiff

/-- The cubic majorant for the frequencies 3 and above telescopes. -/
private lemma cubic_majorant {x : ℝ} (hx : 2 ≤ x) :
    (2 / (x + 1)) ^ 3 ≤ 4 / x ^ 2 - 4 / (x + 1) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by positivity
  field_simp
  nlinarith only [hx]

/-- The cubic majorant including frequency 2 has total mass at most two. -/
private lemma cubic_prefix (N : ℕ) :
    (∑ j ∈ range N, (2 / ((j : ℝ) + 2)) ^ 3) ≤ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    norm_num only [Nat.cast_zero, zero_add, div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow]
    have hp : (∑ j ∈ range N, (2 / ((↑(j + 1) : ℝ) + 2)) ^ 3) ≤ 1 := calc
      _ ≤ ∑ j ∈ range N, (4 / ((j : ℝ) + 2) ^ 2 -
          4 / ((↑(j + 1) : ℝ) + 2) ^ 2) := by
        refine sum_le_sum fun j _ => ?_
        have heq : (↑(j + 1) : ℝ) + 2 = (j : ℝ) + 2 + 1 := by push_cast; ring
        rw [heq]
        exact cubic_majorant (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ = 4 / ((↑(0 : ℕ) : ℝ) + 2) ^ 2 - 4 / ((N : ℝ) + 2) ^ 2 :=
        sum_range_sub' (fun j : ℕ => 4 / ((j : ℝ) + 2) ^ 2) N
      _ ≤ 4 / ((↑(0 : ℕ) : ℝ) + 2) ^ 2 := sub_le_self _ (by positivity)
      _ = 1 := by norm_num
    linarith

/-- Each normalised mode is dominated by a fixed multiple of its inverse frequency. -/
private lemma frequency_bound (x : ℝ) (hx : 2 ≤ x) :
    (1 + 4 * Real.pi ^ 2) / Real.sqrt (1 + (2 * Real.pi * x) ^ 2) ≤
      (7 / 2) * (2 / x) := by
  have hx0 : 0 < x := by linarith
  have hπ := Real.pi_pos
  have hν : 1 + 4 * Real.pi ^ 2 ≤ (7 / 2) * (4 * Real.pi) := by
    nlinarith only [Real.pi_gt_three, mul_le_mul_of_nonneg_left
      (show Real.pi ≤ (13 / 4 : ℝ) by linarith [Real.pi_lt_d2]) hπ.le]
  have hs : 2 * Real.pi * x ≤ Real.sqrt (1 + (2 * Real.pi * x) ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  calc
    _ ≤ ((7 / 2) * (4 * Real.pi)) / (2 * Real.pi * x) :=
      div_le_div_iff_of_pos_left (by positivity) (by positivity) (by positivity) |>.2 hs
      |> fun h => (div_le_div_of_nonneg_right hν (by positivity)).trans h
    _ = _ := by field_simp; norm_num

/-- The off-frequency Fourier series is summable with the required bound
for every exponent at least three. -/
private theorem normalised_fourier_tail_bound (m : ℕ) (hm : 3 ≤ m) :
    let f := fun j : ℕ => ((1 + 4 * Real.pi ^ 2) /
      Real.sqrt (1 + (2 * Real.pi * ((j : ℝ) + 2)) ^ 2)) ^ m
    Summable f ∧ (∑' j, f j) ≤ 2 * (7 / 2 : ℝ) ^ m := by
  intro f
  have hnonneg (j : ℕ) : 0 ≤ f j := by positivity
  have hterm (j : ℕ) : f j ≤ (7 / 2 : ℝ) ^ m * (2 / ((j : ℝ) + 2)) ^ 3 := by
    let x := (j : ℝ) + 2
    have hx : 2 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hx0 : 0 < x := by linarith
    have ht : 2 / x ≤ 1 := (div_le_one hx0).2 hx
    calc
      _ ≤ ((7 / 2) * (2 / x)) ^ m :=
        pow_le_pow_left₀ (by positivity) (frequency_bound x hx) m
      _ = (7 / 2 : ℝ) ^ m * (2 / x) ^ m := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) ht hm) (by positivity)
  have hprefix (N : ℕ) : ∑ j ∈ range N, f j ≤ 2 * (7 / 2 : ℝ) ^ m := calc
    _ ≤ ∑ j ∈ range N, (7 / 2 : ℝ) ^ m * (2 / ((j : ℝ) + 2)) ^ 3 :=
      sum_le_sum fun j _ => hterm j
    _ = (∑ j ∈ range N, (2 / ((j : ℝ) + 2)) ^ 3) * (7 / 2 : ℝ) ^ m := by
      rw [← mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (cubic_prefix N) (by positivity)
  exact ⟨summable_of_sum_range_le hnonneg hprefix, Real.tsum_le_of_sum_range_le hnonneg hprefix⟩

/-- The payoff for the exact complex modes after taking real parts. -/
private theorem complex_fourier_tail_bound (m : ℕ) (hm : 3 ≤ m) :
    let mode := fun j : ℕ =>
      (((1 + 4 * Real.pi ^ 2 : ℝ) : ℂ) /
        (1 + ((2 * Real.pi * ((j : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) ^ m
    Summable mode ∧ |(∑' j, mode j).re| ≤ 2 * (7 / 2 : ℝ) ^ m := by
  intro mode
  have hden (x : ℝ) : ‖(1 : ℂ) + (x : ℂ) * Complex.I‖ =
      Real.sqrt (1 + x ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  have hnorm (j : ℕ) : ‖mode j‖ =
      ((1 + 4 * Real.pi ^ 2) / Real.sqrt (1 + (2 * Real.pi * ((j : ℝ) + 2)) ^ 2)) ^ m := by
    dsimp only [mode]
    rw [norm_pow, norm_div, hden, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨hs, hb⟩ := normalised_fourier_tail_bound m hm
  have hsum : Summable (fun j => ‖mode j‖) := by simpa only [hnorm] using hs
  refine ⟨hsum.of_norm, (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hsum).trans ?_)⟩
  simpa only [hnorm] using hb

/-- The binomial summand in the polynomial is a forward difference at one. -/
private theorem diff_formula (n k : ℕ) :
    (fwdDiff (1 : ℝ))^[k] (fun x : ℝ => x ^ n) 1 =
      ∑ j ∈ range (k + 1), (-1 : ℝ)^j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ)^n := by
  rw [fwdDiff_iter_eq_sum_shift, ← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa using mem_range.mp hj
  have hj' : k - (k - j) = j := by omega
  have harg : k + 1 - j = 1 + (k - j) := by omega
  simp [hj', harg, Nat.choose_symm hjk, zsmul_eq_mul]

/-- Newton's binomial expansion truncated at the degree of the monomial. -/
private theorem newton_power (n t : ℕ) :
    ((t : ℝ) + 1) ^ n =
      ∑ k ∈ range (n + 1), (t.choose k : ℝ) *
        (fwdDiff (1 : ℝ))^[k] (fun x : ℝ => x ^ n) 1 := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℝ) (fun x : ℝ => x ^ n) t 1
  have h' : ((t : ℝ) + 1)^n =
      ∑ k ∈ range (t + 1), (t.choose k : ℝ) *
        (fwdDiff (1 : ℝ))^[k] (fun x : ℝ => x ^ n) 1 := by
    simpa [nsmul_eq_mul, add_comm] using h
  rw [h']
  rcases le_total t n with ht | ht
  · refine sum_subset (range_mono (Nat.succ_le_succ ht)) fun k _ hk => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), Nat.cast_zero, zero_mul]
  · symm
    refine sum_subset (range_mono (Nat.succ_le_succ ht)) fun k _ hk => ?_
    rw [fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (by simp at hk; omega), Pi.zero_apply,
      mul_zero]

/-- A shifted geometric series in the binomial basis. -/
private theorem choose_exp_sum (k : ℕ) :
    HasSum (fun t : ℕ => (t.choose k : ℝ) * Real.exp (-((t : ℝ)+1)))
      (1 / (Real.exp 1 - 1) ^ (k + 1)) := by
  let r := Real.exp (-1)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; norm_num
  have hh := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_right (r ^ (k + 1))
  have hs : HasSum (fun t : ℕ => (((t + k).choose k : ℝ) * r ^ t) * r ^ (k + 1))
      (1 / (Real.exp 1 - 1) ^ (k + 1)) := by
    have heq : 1 / (1 - r) ^ (k + 1) * r ^ (k + 1) = 1 / (Real.exp 1 - 1) ^ (k + 1) := by
      have hratio : Real.exp 1 - 1 = (1 - r) / r := by
        dsimp [r]
        rw [Real.exp_neg]
        field_simp
      rw [hratio, div_pow, one_div_div, div_mul_eq_mul_div, one_mul]
    rw [← heq]
    exact hh
  have hs' : HasSum (fun t : ℕ => ((t + k).choose k : ℝ) * Real.exp (-(((t + k : ℕ) : ℝ)+1)))
      (1 / (Real.exp 1 - 1) ^ (k + 1)) := by
    refine hs.congr_fun fun t => ?_
    rw [mul_assoc, ← pow_add, ← Real.exp_nat_mul]
    push_cast
    congr 2
    ring
  have hzero : ∑ t ∈ range k, (t.choose k : ℝ) * Real.exp (-((t : ℝ)+1)) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp ht)]
  exact (hasSum_nat_add_iff' k).mp (by simpa only [hzero, sub_zero] using hs')

/-- The exponential series evaluated through the finite Newton expansion. -/
private theorem power_exp_sum (n : ℕ) :
    HasSum (fun t : ℕ => ((t : ℝ) + 1)^n * Real.exp (-((t : ℝ)+1)))
      (∑ k ∈ range (n + 1), (1 / (Real.exp 1 - 1) ^ (k + 1)) *
        (fwdDiff (1 : ℝ))^[k] (fun x : ℝ => x ^ n) 1) := by
  refine (hasSum_sum fun k (_ : k ∈ range (n + 1)) =>
    (choose_exp_sum k).mul_right ((fwdDiff (1 : ℝ))^[k] (fun x : ℝ => x ^ n) 1)).congr_fun ?_
  intro t
  rw [newton_power n t, sum_mul]
  exact sum_congr rfl (fun k _ => by ring)

/-- The complex exponential moment has the same norm as the real Gamma integrand. -/
private theorem moment_integrable (n : ℕ) {a : ℂ} (ha : a.re = -1) :
    IntegrableOn (fun x : ℝ => (x : ℂ)^n * Complex.exp (a * x)) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  rw [add_sub_cancel_right] at h
  simp only [Real.rpow_natCast] at h
  refine h.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  simp [Complex.norm_exp, ha, abs_of_pos (show 0 < x from hx), mul_comm]

/-- Integration by parts for the Fourier transform of the half-line exponential. -/
private theorem exp_moment (n : ℕ) {a : ℂ} (ha : a.re = -1) :
    (∫ x : ℝ in Set.Ioi 0, (x : ℂ)^n * Complex.exp (a * x)) =
      (n.factorial : ℂ) / (-a) ^ (n + 1) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  induction n with
  | zero =>
    simp [integral_exp_mul_complex_Ioi (by linarith : a.re < 0) 0, div_eq_mul_inv]
  | succ n ih =>
    let u : ℝ → ℂ := fun x => (x : ℂ)^(n + 1)
    let u' : ℝ → ℂ := fun x => (↑(n + 1) : ℂ) * (x : ℂ)^n
    let v : ℝ → ℂ := fun x => Complex.exp (a * x)
    let v' : ℝ → ℂ := fun x => a * Complex.exp (a * x)
    have hu (x : ℝ) : HasDerivAt u (u' x) x := by
      simpa [u, u', Pi.pow_def] using ((hasDerivAt_id x).ofReal_comp.pow (n + 1))
    have hv (x : ℝ) : HasDerivAt v (v' x) x := by
      simpa [v, v', mul_comm] using
        (((hasDerivAt_id x).ofReal_comp.const_mul a).cexp)
    have huv' : IntegrableOn (u * v') (Set.Ioi 0) := by
      simpa [IntegrableOn, u, v', Pi.mul_def, mul_left_comm] using
        (moment_integrable (n + 1) ha).const_mul a
    have hu'v : IntegrableOn (u' * v) (Set.Ioi 0) := by
      simpa [IntegrableOn, u', v, Pi.mul_def, mul_assoc] using
        (moment_integrable n ha).const_mul ((n + 1 : ℕ) : ℂ)
    have hzero : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have hc : Continuous (u * v) := by dsimp [u, v]; fun_prop
      have h := hc.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt (s := Set.Ioi 0)
      simpa [ContinuousWithinAt, u, v] using h
    have htop : Tendsto (u * v) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp [u, v, Complex.norm_exp, ha, abs_of_nonneg hx]
    have hb := integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ => hu x) (fun x _ => hv x)
      huv' hu'v hzero htop
    have hb' : a * (∫ x : ℝ in Set.Ioi 0, (x : ℂ)^(n + 1) * Complex.exp (a * x)) =
        -((↑(n + 1) : ℂ) * ∫ x : ℝ in Set.Ioi 0, (x : ℂ)^n * Complex.exp (a * x)) := by
      simpa only [u, u', v, v', zero_sub, neg_zero, mul_left_comm _ a, mul_assoc,
        integral_const_mul] using hb
    rw [ih] at hb'
    apply (mul_left_cancel₀ ha0)
    rw [hb', Nat.factorial_succ, Nat.cast_mul, pow_succ (-a) (n + 1)]
    field_simp

/-- The half-line kernel, extended continuously by zero when the degree is positive. -/
private noncomputable def halfKernel (n : ℕ) (x : ℝ) : ℂ :=
  (((max x 0)^n * Real.exp (-x) : ℝ) : ℂ)

/-- The Fourier transform has an elementary rational form. -/
private theorem fourier_kernel (n : ℕ) (hn : 0 < n) (w : ℝ) :
    𝓕 (halfKernel n) w =
      (n.factorial : ℂ) / (1 + (↑(2 * Real.pi * w) : ℂ) * I) ^ (n + 1) := by
  let a : ℂ := -(1 + (↑(2 * Real.pi * w) : ℂ) * I)
  have ha : a.re = -1 := by simp [a, Complex.mul_re]
  have hmoment : (∫ x : ℝ in Set.Ioi 0, (x : ℂ)^n * Complex.exp (a * x)) =
      (n.factorial : ℂ) / (1 + (↑(2 * Real.pi * w) : ℂ) * I) ^ (n + 1) := by
    simpa [a] using exp_moment n ha
  rw [Real.fourier_real_eq_integral_exp_smul, ← hmoment, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx)]
    simp only [halfKernel, max_eq_left hx.le, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_neg, smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [a, Complex.ofReal_mul]
    ring
  · rw [indicator_of_notMem (show x ∉ Set.Ioi 0 from hx)]
    simp [halfKernel, max_eq_right (le_of_not_gt hx), zero_pow hn.ne']

/-- Exponential decay gives the quadratic majorant needed for Poisson summation. -/
private theorem halfKernel_decay (n : ℕ) (hn : 0 < n) :
    halfKernel n =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  constructor
  · apply IsBigO.of_bound 1
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    simp [halfKernel, max_eq_right hx, zero_pow hn.ne', sq_nonneg]
  · apply IsBigO.of_bound 1
    have h := (Real.isLittleO_pow_exp_atTop (n := n + 2)).bound zero_lt_one
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hb : x ^ (n + 2) ≤ Real.exp x := by
      simpa [Real.norm_of_nonneg (pow_nonneg hx0.le _), Real.norm_of_nonneg (Real.exp_pos _).le]
        using hx
    simp only [halfKernel, max_eq_left hx0.le, Complex.norm_real, one_mul]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      abs_of_pos hx0, Real.rpow_neg hx0.le, Real.rpow_two, Real.exp_neg, ← div_eq_mul_inv]
    rw [← one_div]
    apply (le_div_iff₀ (sq_pos_of_pos hx0)).2
    rw [div_mul_eq_mul_div, div_le_one (Real.exp_pos _), ← pow_add]
    exact hb

/-- The Fourier denominator at frequency w. -/
private noncomputable def frequency (w : ℝ) : ℂ := 1 + (↑(2 * Real.pi * w) : ℂ) * I

/-- Opposite frequencies have conjugate denominators. -/
private theorem frequency_neg (w : ℝ) : frequency (-w) = star (frequency w) := by
  simp [frequency, mul_neg, ← neg_mul]

/-- The denominator is nonzero since its real part is one. -/
private theorem frequency_ne_zero (w : ℝ) : frequency w ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [frequency, Complex.mul_re] at this

/-- The first pair has squared modulus 1 + 4π². -/
private theorem frequency_one_mul_conj :
    frequency 1 * star (frequency 1) = ((1 + 4 * Real.pi ^ 2 : ℝ) : ℂ) := by
  rw [← frequency_neg]
  simp only [frequency, mul_one, mul_neg, Complex.ofReal_neg, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  calc
    _ = 1 - (2 * (Real.pi : ℂ)) ^ 2 * I ^ 2 := by ring
    _ = _ := by rw [I_sq]; ring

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

/-- The Fourier modes scaled by the squared modulus of the first denominator. -/
private noncomputable def normalMode (n : ℕ) (w : ℝ) : ℂ :=
  (((1 + 4 * Real.pi ^ 2 : ℝ) : ℂ) / frequency w) ^ (n + 1)

/-- The computed Fourier transform is a constant multiple of the scaled modes. -/
private theorem fourier_scaled (n : ℕ) (hn : 0 < n) (w : ℝ) :
    𝓕 (halfKernel n) w =
      (((n.factorial : ℝ) / (1 + 4 * Real.pi ^ 2) ^ (n + 1) : ℝ) : ℂ) * normalMode n w := by
  have hs : (1 + 4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  rw [fourier_kernel n hn]
  simp only [normalMode, div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  change (n.factorial : ℂ) / frequency w ^ (n + 1) = _
  field_simp [frequency_ne_zero w, Complex.ofReal_ne_zero.mpr hs]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs))).symm

/-- The negative-indexed modes are conjugates of the positive-indexed modes. -/
private theorem normalMode_neg (n : ℕ) (w : ℝ) : normalMode n (-w) = star (normalMode n w) := by
  simp [normalMode, frequency_neg]

/-- The first normalised mode is the conjugate of the binomial expression. -/
private theorem normalMode_one (n : ℕ) : (normalMode n 1).re = ((frequency 1) ^ (n + 1)).re := by
  rw [normalMode, ← frequency_one_mul_conj, mul_div_cancel_left₀ _ (frequency_ne_zero 1)]
  simp [← map_pow]

/-- The integer samples of the half-line kernel sum to the positive exponential series. -/
private theorem halfKernel_samples (n : ℕ) (hn : 0 < n) :
    (∑' j : ℤ, halfKernel n j) =
      (↑(∑' t : ℕ, ((t : ℝ)+1)^n * Real.exp (-((t : ℝ)+1))) : ℂ) := by
  let f : ℤ → ℂ := fun j => halfKernel n j
  let A : ℝ := ∑' t : ℕ, ((t : ℝ)+1)^n * Real.exp (-((t : ℝ)+1))
  have hp : HasSum (fun t : ℕ => f (↑(t + 1 : ℕ))) (A : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr (power_exp_sum n).summable.hasSum).congr_fun fun t => ?_
    have ht : 0 ≤ (t : ℝ) + 1 := by positivity
    simp [f, halfKernel, Nat.cast_add, max_eq_left ht]
  have h0 : f 0 = 0 := by simp [f, halfKernel, zero_pow hn.ne']
  have hpos : HasSum (fun t : ℕ => f t) (A : ℂ) :=
    (hasSum_nat_add_iff' 1).mp (by simpa only [Finset.sum_range_one, Int.natCast_zero,
      h0, sub_zero] using hp)
  have hneg : HasSum (fun t : ℕ => f (-((t : ℤ)+1))) 0 := by
    refine hasSum_zero.congr_fun fun t => ?_
    have ht : -((t : ℝ)+1) ≤ 0 := neg_nonpos.mpr (by positivity)
    simp only [f, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, halfKernel,
      max_eq_right ht, zero_pow hn.ne', zero_mul, Complex.ofReal_zero]
  exact (hpos.of_nat_of_neg_add_one hneg).tsum_eq.trans (add_zero _)

/-- The real Poisson identity, with the zero and first modes separated. -/
private theorem poisson_moments (n : ℕ) (hn : 2 ≤ n) :
    (∑' t : ℕ, ((t : ℝ)+1)^n * Real.exp (-((t : ℝ)+1))) =
      (n.factorial : ℝ) + (2 * (n.factorial : ℝ) / (1 + 4 * Real.pi ^ 2) ^ (n + 1)) *
        ((normalMode n 1).re + (∑' j : ℕ, normalMode n ((j : ℝ) + 2)).re) := by
  have hn' : 0 < n := by omega
  have htail : Summable (fun j : ℕ => normalMode n ((j : ℝ)+2)) :=
    (complex_fourier_tail_bound (n + 1) (by omega)).1
  have hpos : Summable (fun j : ℕ => normalMode n (j : ℝ)) := by
    apply (summable_nat_add_iff (f := fun j : ℕ => normalMode n (j : ℝ)) 2).mp
    simpa only [Nat.cast_add, Nat.cast_ofNat] using htail
  let f : ℤ → ℂ := fun j => normalMode n j
  have hsum : Summable f := Summable.of_nat_of_neg
    (by simpa [f] using hpos)
    (by simpa only [f, Int.cast_neg, Int.cast_natCast, normalMode_neg, summable_star_iff]
      using hpos)
  have hf : Summable (fun j : ℤ => 𝓕 (halfKernel n) j) := by
    simp_rw [fourier_scaled n hn']
    exact hsum.mul_left _
  have hc : Continuous (halfKernel n) := by unfold halfKernel; fun_prop
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc
    (show (1 : ℝ) < 2 by norm_num) (halfKernel_decay n hn') hf 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hp
  rw [halfKernel_samples n hn'] at hp
  simp_rw [fourier_scaled n hn'] at hp
  rw [tsum_mul_left] at hp
  have h := congrArg Complex.re hp
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  rw [Complex.re_tsum hsum] at h
  have heven : (fun j : ℤ => (f j).re).Even := by
    intro j
    simp [f, normalMode_neg]
  have hre := (Complex.hasSum_re hsum.hasSum).summable
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hre,
    tsum_pnat_eq_tsum_succ (f := fun t : ℕ => (f (t : ℤ)).re), two_nsmul] at h
  have hpos' : Summable (fun j : ℕ => (normalMode n ((j : ℝ)+1)).re) := by
    have h := (summable_nat_add_iff (f := fun j : ℕ => (normalMode n (j : ℝ)).re) 1).mpr
      (Complex.hasSum_re hpos.hasSum).summable
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hspl := hpos'.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_add] at hspl
  simp only [f, Int.cast_natCast, Int.cast_zero, Nat.cast_add, Nat.cast_one,
    Int.cast_add, Int.cast_one] at h
  rw [hspl] at h
  have htailre := Complex.re_tsum htail
  have hshift (i : ℕ) : (↑(i+1 : ℕ) : ℝ) + 1 = (i : ℝ) + 2 := by push_cast; ring
  simp_rw [hshift] at h
  rw [← htailre] at h
  have hmode0 : (normalMode n 0).re = (1 + 4 * Real.pi ^ 2) ^ (n + 1) := by
    simp only [normalMode, frequency, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
      div_one, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hmode0] at h
  have hs : (1 + 4 * Real.pi ^ 2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rw [h]
  field_simp [hs]
  ring

/-- The polynomial in e is the exponential sum minus its zero Fourier mode, scaled. -/
private theorem Q_from_samples (n : ℕ) :
    Q n = (Real.exp 1 - 1)^(n + 1) *
      ((∑' t : ℕ, ((t : ℝ)+1)^n * Real.exp (-((t : ℝ)+1))) - (n.factorial : ℝ)) := by
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [(power_exp_sum n).tsum_eq]
  conv_rhs => rw [mul_sub, Finset.mul_sum]
  rw [Q, neg_mul, neg_add_eq_sub]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hpow : (Real.exp 1 - 1)^(n + 1) * (1 / (Real.exp 1 - 1)^(k + 1)) =
      (Real.exp 1 - 1)^(n - k) := by
    have hsplit : n + 1 = (n - k)+(k + 1) := by have := mem_range.mp hk; omega
    rw [hsplit, pow_add, mul_assoc, ← mul_div_assoc, mul_one,
      div_self (pow_ne_zero _ he.ne'), mul_one]
  rw [← mul_assoc, hpow, diff_formula]

/-- The exact identity for the normalised difference in H1. -/
private theorem h1_identity (n : ℕ) (hn : 2 ≤ n) :
    let L := 2 * (n.factorial : ℝ) * (Real.exp 1 - 1) ^ (n + 1) /
      (1 + 4 * Real.pi ^ 2) ^ (n + 1)
    Q n / L - P n = (∑' j : ℕ, normalMode n ((j : ℝ)+2)).re := by
  dsimp only
  have hp : P n = (normalMode n 1).re := by
    rw [normalMode_one]
    simpa [P, frequency] using (re_binomial (2 * Real.pi) (n + 1)).symm
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hs : 0 < (1 + 4 * Real.pi ^ 2 : ℝ) := by positivity
  rw [Q_from_samples n, poisson_moments n hn, add_sub_cancel_left, hp]
  field_simp [he.ne', hf.ne', hs.ne']
  ring

/-- The absolute error is bounded by the summable majorant for the higher modes. -/
theorem OMA.solution : OMA.R_mse_5133875_R1.H1 := by
  intro n hn
  dsimp only
  rw [h1_identity n hn]
  exact (complex_fourier_tail_bound (n + 1) (by omega)).2
