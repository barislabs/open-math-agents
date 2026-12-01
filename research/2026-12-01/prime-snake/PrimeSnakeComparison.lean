import PrimeSnakeAbel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# A comparison sequence for signed relative gaps

Credit: AI agents by Baris Ari

In each block of four, all terms use the same logarithm. The second term receives a unit
increment. Each signed pair of unweighted gaps then sums to `-1`, while the signed relative
pair is bounded above by a negative multiple of the increment of `log (log x)`.
-/

namespace PrimeSnakeH2.Comparison

open Filter Finset Real
open scoped Topology

/-- The left endpoint of the underlying arithmetic block. -/
private def block (m : ℕ) : ℝ := 4 * m + 4

/-- Every block starts at a value at least four. -/
private theorem block_ge_four (m : ℕ) : 4 ≤ block m := by
  unfold block
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Block endpoints tend to infinity. -/
private theorem block_atTop : Tendsto block atTop atTop := by
  exact tendsto_atTop_add_const_right _ 4 (tendsto_natCast_atTop_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 4))

/-- Within each block, perturb the second entry by one. -/
noncomputable def x (n : ℕ) : ℝ :=
  ((n : ℝ) + 4) * log (block (n / 4)) + if n % 4 = 1 then 1 else 0

/-- The logarithmic factor is large enough to preserve strict monotonicity. -/
private theorem one_lt_log_block (m : ℕ) : 1 < log (block m) := by
  have h₄ : 1 < log 4 := by rw [log_four_eq]; linarith [log_two_gt_d9]
  exact h₄.trans_le (log_le_log (by norm_num) (block_ge_four m))

/-- The explicit expression for an entry at offset `r < 4`. -/
private theorem x_block (m r : ℕ) (hr : r < 4) :
    x (4 * m + r) = (block m + r) * log (block m) + if r = 1 then 1 else 0 := by
  have hdiv : (4 * m + r) / 4 = m := by omega
  have hmod : (4 * m + r) % 4 = r := by omega
  simp only [x, hdiv, hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, block]
  ring

/-- The entry at the beginning of a block has no perturbation. -/
private theorem x_block_zero (m : ℕ) : x (4 * m) = block m * log (block m) := by
  simpa using x_block m 0 (by decide)

/-- The jump in `log` between two positive arguments is at most their relative increment. -/
private theorem log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log b - log a ≤ (b - a) / a := by
  rw [← log_div hb.ne' ha.ne', sub_div, div_self ha.ne']
  exact log_le_sub_one_of_pos (div_pos hb ha)

/-- All consecutive increments are positive and at most nine times the block logarithm. -/
private theorem gap_bounds (n : ℕ) :
    0 < x (n + 1) - x n ∧ x (n + 1) - x n ≤ 9 * log (block (n / 4)) := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r : ℕ, r < 4 ∧ n = 4 * m + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by decide), by omega⟩
  rw [show (4 * m + r) / 4 = m by omega]
  have hl := one_lt_log_block m
  interval_cases r
  case «0» | «1» | «2» =>
    norm_num [Nat.add_assoc, x_block, x_block_zero]
    constructor <;> nlinarith
  case «3» =>
    rw [show 4 * m + 3 + 1 = 4 * (m + 1) + 0 by omega]
    norm_num [x_block, x_block_zero]
    have hb := block_ge_four m
    have hnext : block (m + 1) = block m + 4 := by simp [block, Nat.cast_add]; ring
    have hLog : log (block m) ≤ log (block (m + 1)) :=
      log_le_log (by linarith) (by rw [hnext]; linarith)
    have hUpper : (block m + 4) * (log (block (m + 1)) - log (block m)) ≤ 8 := by
      apply (mul_le_mul_of_nonneg_left
        (log_sub_le (by linarith : 0 < block m) (by rw [hnext]; linarith))
        (by linarith : 0 ≤ block m + 4)).trans
      rw [hnext, add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ (by linarith)]
      linarith
    rw [hnext]
    rw [hnext] at hLog hUpper
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ block m + 4 by linarith)
      (sub_nonneg.mpr hLog)]

/-- The comparison sequence increases strictly. -/
theorem x_strictMono : StrictMono x :=
  strictMono_nat_of_lt_succ fun n ↦ sub_pos.mp (gap_bounds n).1

/-- The denominator of each relative gap is positive. -/
theorem x_pos (n : ℕ) : 0 < x n := by
  apply lt_of_lt_of_le _ (x_strictMono.monotone (Nat.zero_le n))
  norm_num [x, block, log_pos (by norm_num : (1 : ℝ) < 4)]

/-- Even the squares of all consecutive relative gaps are summable. -/
theorem x_square_summable :
    Summable (fun n : ℕ ↦ ((x (n + 1) - x n) / x n) ^ 2) := by
  have hp := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have hs := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 4).mpr hp
  apply (hs.mul_left 81).of_norm_bounded
  intro n
  have hBump : 0 ≤ (if n % 4 = 1 then (1 : ℝ) else 0) := by split <;> norm_num
  have h0 : 0 ≤ (x (n + 1) - x n) / x n := div_nonneg (gap_bounds n).1.le (x_pos n).le
  have h1 : (x (n + 1) - x n) / x n ≤ 9 / ((n : ℝ) + 4) := by
    rw [div_le_div_iff₀ (x_pos n) (by positivity)]
    have hX : ((n : ℝ) + 4) * log (block (n / 4)) ≤ x n := le_add_of_nonneg_right hBump
    nlinarith [mul_le_mul_of_nonneg_right (gap_bounds n).2
      (show 0 ≤ (n : ℝ) + 4 by positivity)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (9 / ((n : ℝ) + 4)) ^ 2 := by gcongr
    _ = _ := by simp only [Nat.cast_add, Nat.cast_ofNat, div_pow]; ring

/-- The block truncation changes the logarithmic factor by a quantity tending to zero. -/
private theorem log_block_sub_tendsto :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 4) - log (block (n / 4))) atTop (𝓝 0) := by
  have hTop := block_atTop.comp (Nat.tendsto_div_const_atTop (n := 4) (by decide))
  have hBound := (tendsto_const_nhds (x := (3 : ℝ))).div_atTop hTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound ?_ ?_
  · intro n
    apply sub_nonneg.mpr (log_le_log (by unfold block; positivity) ?_)
    unfold block
    exact_mod_cast (show 4 * (n / 4) + 4 ≤ n + 4 by omega)
  · intro n
    refine (log_sub_le (by unfold block; positivity) (by positivity)).trans ?_
    apply div_le_div_of_nonneg_right _ (zero_le_four.trans (block_ge_four _))
    rw [sub_le_iff_le_add]
    unfold block
    exact_mod_cast (show n + 4 ≤ 3 + (4 * (n / 4) + 4) by omega)

/-- The sequence has the same leading asymptotic as the nth prime. -/
theorem x_pnt_scale :
    Tendsto (fun n : ℕ ↦ x n / (((n : ℝ) + 4) * log ((n : ℝ) + 4))) atTop (𝓝 1) := by
  have hTop := tendsto_atTop_add_const_right _ (4 : ℝ) tendsto_natCast_atTop_atTop
  have hLog := tendsto_log_atTop.comp hTop
  have hb : Tendsto (fun n : ℕ ↦
      (if n % 4 = 1 then (1 : ℝ) else 0) / (((n : ℝ) + 4) * log ((n : ℝ) + 4)))
      atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero
      (b := (0 : ℝ)) (B := 1) ?_ ?_ (hTop.atTop_mul_atTop₀ hLog)
    all_goals exact Eventually.of_forall fun n ↦ by split <;> norm_num
  have ht := (log_block_sub_tendsto.div_atTop hLog).const_sub (1 : ℝ)
  convert ht.add hb using 1
  · funext n
    have hn : (0 : ℝ) < n + 4 := by positivity
    have hl : 0 < log ((n : ℝ) + 4) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [x, Function.comp_apply]
    field_simp [hn.ne', hl.ne']
    ring
  · norm_num

/-- Pairing an even number of terms preserves the exact partial sum. -/
private theorem partial_pairs (a : ℕ → ℝ) (n : ℕ) :
    partialSum a (2 * n) = partialSum (fun k ↦ a (2 * k) + a (2 * k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * n.succ = (2 * n + 1) + 1 by omega]
    unfold partialSum at *
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

/-- The two signed gaps in one block, before normalisation. -/
private theorem signedGaps (m : ℕ) :
    signedGap x (2 * m) = -log (block m) - 1 ∧
      signedGap x (2 * m + 1) = log (block m) := by
  constructor <;> norm_num [signedGap, gapSign, Nat.even_add, Nat.even_mul, Nat.add_assoc,
    Nat.mul_add, ← Nat.mul_assoc, x_block, x_block_zero] <;> ring

/-- The exact signed sum across `n` whole blocks. -/
theorem x_unweighted (n : ℕ) : partialSum (signedGap x) (2 * n) = -(n : ℝ) := by
  rw [partial_pairs]
  simp [partialSum, (signedGaps _).1, (signedGaps _).2, sub_eq_add_neg]

/-- The sum after the first gap of a new block. -/
private theorem x_unweighted_odd (m : ℕ) :
    partialSum (signedGap x) (2 * m + 1) = -(m : ℝ) - log (block m) - 1 := by
  rw [partialSum, sum_range_succ, ← partialSum, x_unweighted, (signedGaps m).1]
  ring

/-- The signed unweighted imbalance is little-o of the denominator in this model. -/
theorem x_unweighted_small :
    Tendsto (fun n ↦ |partialSum (signedGap x) (n + 1)| / x (2 * n)) atTop (𝓝 0) := by
  have ht := block_atTop.comp (Nat.tendsto_div_const_atTop (n := 2) (by decide))
  have hl := tendsto_log_atTop.comp ht
  have hInvLog := hl.inv_tendsto_atTop
  have hInv := ht.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add, Function.comp_apply] using hInvLog.add hInv)
    (fun n ↦ div_nonneg (abs_nonneg _) (x_pos _).le) ?_
  intro n
  let m := n / 2
  have hLog := one_lt_log_block m
  have hb := block_ge_four m
  have hsize : |partialSum (signedGap x) (n + 1)| ≤ (m : ℝ) + 1 + log (block m) := by
    have hCases : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
    rcases hCases with he | ho
    · rw [he, x_unweighted_odd, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) m])]
      linarith
    · rw [ho, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, x_unweighted,
        abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      push_cast
      linarith
  have hFloor : block m * log (block m) ≤ x (2 * n) := by
    rw [← x_block_zero]
    exact x_strictMono.monotone (by dsimp [m]; omega)
  have hM : (m : ℝ) + 1 ≤ block m := by unfold block; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hDen : 0 < block m * log (block m) := mul_pos (by linarith) (by linarith)
  change _ ≤ (log (block m))⁻¹ + (block m)⁻¹
  calc
    _ ≤ ((m : ℝ) + 1 + log (block m)) / (block m * log (block m)) :=
      div_le_div₀ ((abs_nonneg _).trans hsize) hsize hDen hFloor
    _ ≤ (block m + log (block m)) / (block m * log (block m)) :=
      div_le_div_of_nonneg_right (by linarith) hDen.le
    _ = _ := by
      field_simp [show block m ≠ 0 by linarith, show log (block m) ≠ 0 by linarith]

/-- A whole block contributes at most minus one quarter of a log-log increment. -/
private theorem signedRelative_pair (m : ℕ) :
    signedRelative x (2 * m) + signedRelative x (2 * m + 1) ≤
      (log (log (block m)) - log (log (block (m + 1)))) / 4 := by
  have hb := block_ge_four m
  have hl := one_lt_log_block m
  have hlNext := one_lt_log_block (m + 1)
  have hnext : block (m + 1) = block m + 4 := by simp [block, Nat.cast_add]; ring
  have hLog := log_sub_le (a := block m) (b := block (m + 1))
    (by linarith) (by rw [hnext]; linarith)
  have hLogLog := log_sub_le (a := log (block m)) (b := log (block (m + 1)))
    (by linarith) (by linarith)
  have hd : block (m + 1) - block m = 4 := by rw [hnext, add_sub_cancel_left]
  rw [hd] at hLog
  have hMain : (log (log (block (m + 1))) - log (log (block m))) / 4 ≤
      1 / (block m * log (block m)) := by
    calc
      _ ≤ (4 / block m / log (block m)) / 4 :=
        div_le_div_of_nonneg_right (hLogLog.trans
          (div_le_div_of_nonneg_right hLog (by linarith))) (by norm_num)
      _ = _ := by field_simp [show block m ≠ 0 by linarith,
          show log (block m) ≠ 0 by linarith]
  rw [signedRelative, signedRelative, (signedGaps m).1, (signedGaps m).2,
    show 2 * (2 * m) = 4 * m by omega, show 2 * (2 * m + 1) = 4 * m + 2 by omega,
    x_block_zero, x_block m 2 (by decide)]
  norm_num
  calc
    _ ≤ -(1 / (block m * log (block m))) := by
      field_simp [show 0 < block m by linarith, show 0 < log (block m) by linarith,
        show 0 < block m + 2 by linarith]
      nlinarith
    _ ≤ _ := by linarith

/-- Even partial sums of the signed relative gaps tend to minus infinity. -/
theorem x_even_tends_atBot :
    Tendsto (fun n ↦ partialSum (signedRelative x) (2 * n)) atTop atBot := by
  have hLog := tendsto_log_atTop.comp (tendsto_log_atTop.comp block_atTop)
  apply tendsto_atBot_mono (fun n ↦ ?_) (f := fun n ↦
    (log (log (block 0)) - log (log (block n))) / 4)
  · have hNeg := tendsto_neg_atTop_atBot.comp hLog
    have hShift := tendsto_atBot_add_const_right _ (log (log (block 0))) hNeg
    simpa only [sub_eq_add_neg, add_comm, Function.comp_apply] using
      hShift.atBot_div_const (show (0 : ℝ) < 4 by norm_num)
  · rw [partial_pairs, partialSum]
    calc
      _ ≤ ∑ k ∈ range n, (log (log (block k)) - log (log (block (k + 1)))) / 4 :=
        sum_le_sum fun k _ ↦ signedRelative_pair k
      _ = _ := by simp only [div_eq_mul_inv, ← sum_mul, sum_range_sub']

/-- PNT growth and square summability do not force a finite signed limit. -/
theorem x_no_finite_limit :
    ¬ ∃ l : ℝ, Tendsto (partialSum (signedRelative x)) atTop (𝓝 l) := by
  rintro ⟨l, h⟩
  exact not_tendsto_nhds_of_tendsto_atBot x_even_tends_atBot l
    (h.comp (tendsto_id.const_mul_atTop' (by decide : 0 < (2 : ℕ))))

#print axioms x_strictMono
#print axioms x_pos
#print axioms x_pnt_scale
#print axioms x_square_summable
#print axioms x_unweighted
#print axioms x_unweighted_small
#print axioms x_even_tends_atBot
#print axioms x_no_finite_limit

end PrimeSnakeH2.Comparison
