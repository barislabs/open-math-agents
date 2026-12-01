import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Credit: AI agents by Baris Ari

An eventual relative gap bound by a constant times the inverse (1 + ε)-th
power of the logarithm suffices for square summability. In logarithmic
coordinates, the mean value theorem bounds each square by a telescoping
difference of inverse ε-th powers.
-/

namespace SnakeProduct

open Filter Finset Real Set

/-- A reciprocal-power difference controls a weighted increment. -/
private lemma weighted_increment {a b r D : ℝ}
    (ha : 0 < a) (hab : a < b) (hD : b ≤ D * a) (hr : 0 < r) :
    (b - a) / a ^ (1 + r) ≤ D ^ (1 + r) / r * (a ^ (-r) - b ^ (-r)) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t : ℝ => -(t ^ (-r))) (r / x ^ (1 + r)) x := by
    simpa only [show -r - 1 = -(1 + r) by ring, rpow_neg hx.le, neg_mul, neg_neg,
      neg_div, Pi.neg_def, ← div_eq_mul_inv]
      using! (hasDerivAt_rpow_const (p := -r) (Or.inl hx.ne')).neg
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => -(t ^ (-r))) (fun x => r / x ^ (1 + r)) hab
    (fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (ha.trans hx.1))
  have hc0 := ha.trans hc.1
  have hDa := hc0.le.trans (hc.2.le.trans hD)
  have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_left hDa ha
  have hdiff : 0 ≤ a ^ (-r) - b ^ (-r) := by
    apply sub_nonneg.mpr
    exact rpow_le_rpow_of_nonpos ha hab.le (neg_nonpos.mpr hr.le)
  have heq : b - a = c ^ (1 + r) / r * (a ^ (-r) - b ^ (-r)) := by
    have hs' := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hs
    field_simp [hr.ne', (rpow_pos_of_pos hc0 _).ne'] at hs' ⊢
    linarith
  apply (div_le_iff₀ (rpow_pos_of_pos ha _)).mpr
  rw [heq]
  calc
    _ ≤ (D * a) ^ (1 + r) / r * (a ^ (-r) - b ^ (-r)) := by
      gcongr
      exact hc.2.le.trans hD
    _ = _ := by rw [mul_rpow hD0 ha.le]; ring

/-- Consecutive relative gaps are square summable under an eventual logarithmic bound. -/
theorem summable_of_log_gap (p : ℕ → ℝ) (hp : StrictMono p)
    (C r : ℝ) (hC : 0 ≤ C) (hr : 0 < r)
    (h : ∀ᶠ n in atTop, 1 ≤ log (p n) ∧ 0 < p n ∧
      (p (n + 1) - p n) / p n ≤ C / log (p n) ^ (1 + r)) :
    Summable (fun n => ((p (n + 1) - p n) / p n) ^ 2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  apply (summable_nat_add_iff (f := fun n => ((p (n + 1) - p n) / p n) ^ 2) N).1
  let K := C * (1 + C) * ((1 + C) ^ (1 + r) / r)
  let w (n : ℕ) := log (p (n + N)) ^ (-r)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply summable_of_sum_range_le (c := K * w 0) (fun n => sq_nonneg _)
  intro m
  have hpoint (n : ℕ) :
      ((p (n + N + 1) - p (n + N)) / p (n + N)) ^ 2 ≤ K * (w n - w (n + 1)) := by
    let u := p (n + N)
    let v := p (n + N + 1)
    let d := (v - u) / u
    obtain ⟨ha, hu, hgap⟩ : 1 ≤ log u ∧ 0 < u ∧ d ≤ C / log u ^ (1 + r) :=
      hN (n + N) (Nat.le_add_left N n)
    have huv : u < v := hp (Nat.lt_succ_self _)
    have hv := hu.trans huv
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr huv.le) hu.le
    have hdC : d ≤ C := hgap.trans (div_le_self hC (one_le_rpow ha (by linarith)))
    have hratio : v / u = 1 + d := by dsimp [d]; field_simp; ring
    have hlog : log (1 + d) = log v - log u := by rw [← hratio, log_div hv.ne' hu.ne']
    have hupper : log v - log u ≤ d := by
      simpa only [← hlog, add_sub_cancel_left] using
        log_le_sub_one_of_pos (by positivity : 0 < 1 + d)
    have hlower : d ≤ (1 + C) * (log v - log u) := by
      have hδ := sub_nonneg.mpr (log_le_log hu huv.le)
      have hbound := (div_le_iff₀ (by positivity : 0 < d + 2)).mp
        (le_log_one_add_of_nonneg hd)
      rw [hlog] at hbound
      nlinarith only [hbound, mul_le_mul_of_nonneg_left hdC hδ, mul_nonneg hC hδ]
    have hb : log v ≤ (1 + C) * log u := by
      have := mul_le_mul_of_nonneg_left ha hC
      linarith
    have htel := weighted_increment (lt_of_lt_of_le zero_lt_one ha)
      (log_lt_log hu huv) hb hr
    change d ^ 2 ≤ K * (w n - w (n + 1))
    have hw : w n - w (n + 1) = log u ^ (-r) - log v ^ (-r) := by
      simp only [w, u, v, Nat.add_right_comm n 1 N]
    rw [hw]
    calc
      d ^ 2 ≤ (C / log u ^ (1 + r)) * ((1 + C) * (log v - log u)) := by
        rw [sq]
        exact mul_le_mul hgap hlower hd (by positivity)
      _ = C * (1 + C) * ((log v - log u) / log u ^ (1 + r)) := by ring
      _ ≤ _ := by
        dsimp [K]
        rw [mul_assoc (C * (1 + C))]
        exact mul_le_mul_of_nonneg_left htel (by positivity)
  calc
    _ ≤ ∑ n ∈ range m, K * (w n - w (n + 1)) := by
      exact sum_le_sum fun n _ => by
        simpa only [Nat.add_right_comm n 1 N] using hpoint n
    _ = K * (w 0 - w m) := by rw [← mul_sum, sum_range_sub' w]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (rpow_nonneg
      (zero_le_one.trans (hN (m + N) (Nat.le_add_left N m)).1) _)) hK

#print axioms summable_of_log_gap

end SnakeProduct
