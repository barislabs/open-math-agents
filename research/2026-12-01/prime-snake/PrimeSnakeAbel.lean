import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Nth

/-!
# Signed relative gaps in the prime snake-product

Credit: AI agents by Baris Ari

Summation by parts isolates the boundary term and an absolutely summable kernel under a power
saving for the signed unweighted sums. The proof uses Bernoulli's inequality to dominate the
kernel by consecutive differences of the denominator to a negative power.
-/

namespace PrimeSnakeH2

open Filter Finset
open scoped Topology

/-- The first `n` terms, summed in order. -/
noncomputable def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, a k

/-- The sign of the relative gap in factor `k` of the snake-product. -/
def gapSign (k : ℕ) : ℝ := if Even k then -1 else 1

/-- The selected signed gap before division by its left endpoint. -/
def signedGap (x : ℕ → ℝ) (k : ℕ) : ℝ := gapSign k * (x (2 * k + 1) - x (2 * k))

/-- The selected signed relative gap. -/
noncomputable def signedRelative (x : ℕ → ℝ) (k : ℕ) : ℝ := signedGap x k / x (2 * k)

/-- The endpoint and kernel use the weight at the last summand and the next weight. -/
theorem abel (a w : ℕ → ℝ) (n : ℕ) :
    partialSum (fun k ↦ a k * w k) (n + 1) =
      partialSum a (n + 1) * w n +
        partialSum (fun k ↦ partialSum a (k + 1) * (w k - w (k + 1))) n := by
  calc
    _ = w n * partialSum a (n + 1) -
          ∑ k ∈ range n, (w (k + 1) - w k) * partialSum a (k + 1) := by
      simpa only [partialSum, smul_eq_mul, add_tsub_cancel_right, mul_comm (w _)]
        using sum_range_by_parts w a (n + 1)
    _ = _ := by
      rw [mul_comm (w n), sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun k _ ↦ by ring

/-- A positive antitone sequence has summable consecutive differences. -/
private theorem summable_difference {v : ℕ → ℝ} (hv : Antitone v) (hn : ∀ k, 0 ≤ v k) :
    Summable (fun k ↦ v k - v (k + 1)) := by
  refine summable_of_sum_range_le (c := v 0) (fun k ↦ sub_nonneg.mpr (hv (Nat.le_succ k))) ?_
  intro n
  rw [sum_range_sub']
  exact sub_le_self _ (hn n)

/-- The finite Abel identity gives ordinary convergence with a vanishing endpoint. -/
theorem tendsto_of_abel {a w : ℕ → ℝ}
    (hEnd : Tendsto (fun n ↦ partialSum a (n + 1) * w n) atTop (𝓝 0))
    (hKernel : Summable (fun k ↦ partialSum a (k + 1) * (w k - w (k + 1)))) :
    ∃ s : ℝ, Tendsto (partialSum (fun k ↦ a k * w k)) atTop (𝓝 s) := by
  refine ⟨∑' k, partialSum a (k + 1) * (w k - w (k + 1)), ?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp only [abel]
  simpa only [zero_add, partialSum] using
    hEnd.add hKernel.hasSum.tendsto_sum_nat

/-- Bernoulli's inequality bounds the reciprocal difference by a power difference. -/
private theorem power_difference {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hs : 0 < s) (hs₁ : s ≤ 1) :
    x ^ (1 - s) * (x⁻¹ - y⁻¹) ≤ (x ^ (-s) - y ^ (-s)) / s := by
  have hy := hx.trans_le hxy
  have hBern := rpow_one_add_le_one_add_mul_self
    (s := x / y - 1) (by linarith [div_nonneg hx.le hy.le]) hs.le hs₁
  rw [show 1 + (x / y - 1) = x / y by ring] at hBern
  have hRatio : x ^ (-s) * (x / y) ^ s = y ^ (-s) := by
    rw [Real.div_rpow hx.le hy.le, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hx s)]
  have hScaled := mul_le_mul_of_nonneg_left hBern (Real.rpow_nonneg hx.le (-s))
  rw [hRatio] at hScaled
  apply (le_div_iff₀ hs).mpr
  rw [sub_eq_add_neg 1 s, Real.rpow_add hx, Real.rpow_one]
  linear_combination (norm := (field_simp [hx.ne', hy.ne']; ring_nf; norm_num)) hScaled

/-- An eventual power saving in the unweighted sums suffices for reciprocal weights. -/
theorem tendsto_of_power_saving {a d : ℕ → ℝ} (hd : Monotone d) (hp : ∀ k, 0 < d k)
    (ht : Tendsto d atTop atTop) {s C : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hC : 0 ≤ C)
    (hA : ∀ᶠ k in atTop, |partialSum a (k + 1)| ≤ C * d k ^ (1 - s)) :
    ∃ l : ℝ, Tendsto (partialSum (fun k ↦ a k / d k)) atTop (𝓝 l) := by
  let v (k : ℕ) := d k ^ (-s)
  have hv : Antitone v := fun _ _ hij ↦ Real.rpow_le_rpow_of_nonpos (hp _) (hd hij)
    (neg_nonpos.mpr hs.le)
  have hnv (k : ℕ) : 0 ≤ v k := Real.rpow_nonneg (hp k).le _
  have hv₀ : Tendsto v atTop (𝓝 0) := (tendsto_rpow_neg_atTop hs).comp ht
  simp only [div_eq_mul_inv]
  apply tendsto_of_abel (w := fun k ↦ (d k)⁻¹)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hv₀.const_mul C) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hA] with k hk
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp k))]
    calc
      |partialSum a (k + 1)| * (d k)⁻¹ ≤ (C * d k ^ (1 - s)) * (d k)⁻¹ :=
        mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr (hp k).le)
      _ = C * v k := by
        change (C * d k ^ (1 - s)) * (d k)⁻¹ = C * d k ^ (-s)
        rw [Real.rpow_sub (hp k) 1 s, Real.rpow_one, Real.rpow_neg (hp k).le]
        field_simp [(hp k).ne', (Real.rpow_pos_of_pos (hp k) s).ne']
  · apply ((summable_difference hv hnv).mul_left (C / s)).of_norm_bounded_eventually_nat
    filter_upwards [hA] with k hk
    have hDiff : 0 ≤ (d k)⁻¹ - (d (k + 1))⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (hp k) (hd (Nat.le_succ k)))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hDiff]
    calc
      _ ≤ (C * d k ^ (1 - s)) * ((d k)⁻¹ - (d (k + 1))⁻¹) :=
        mul_le_mul_of_nonneg_right hk hDiff
      _ ≤ C / s * (v k - v (k + 1)) := by
        rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (power_difference (hp k) (hd (Nat.le_succ k)) hs hs₁) hC

/-- The `(j+1)`-st prime, with the zero-based indexing of OMA. -/
noncomputable def q (j : ℕ) : ℝ := (Nat.nth Nat.Prime j : ℝ)

/-- The signed convergence proposition in the landed H2 reduction. -/
def H2 : Prop := ∃ l : ℝ, Tendsto (partialSum (signedRelative q)) atTop (𝓝 l)

/-- A power saving for the signed gaps at indices 0 and 2 modulo 4 implies H2. -/
theorem h2_of_power_saving {s C : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hC : 0 ≤ C)
    (hA : ∀ᶠ k in atTop, |partialSum (signedGap q) (k + 1)| ≤ C * q (2 * k) ^ (1 - s)) : H2 := by
  have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp
    (strictMono_id.const_mul (by decide : 0 < (2 : ℕ)))
  have hPos (k : ℕ) : 0 < q (2 * k) := by
    unfold q
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * k)).pos
  exact tendsto_of_power_saving (fun _ _ hij ↦ Nat.cast_le.mpr (hm.monotone hij)) hPos
    (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop) hs hs₁ hC hA

#print axioms abel
#print axioms tendsto_of_abel
#print axioms tendsto_of_power_saving
#print axioms h2_of_power_saving

end PrimeSnakeH2
