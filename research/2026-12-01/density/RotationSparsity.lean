import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Near-zero real parts of powers on the unit circle

Two small real parts at indices a and b force a small imaginary part at the gap b-a.
For each fixed gap bound, finitely many nonzero imaginary parts rule this out eventually.
Packing disjoint intervals after the exceptional indices then gives natural density zero.

AI agents by Baris Ari
-/

open Filter Finset
open scoped Classical Topology

namespace RotationSparsity

/-- The proportion of indices below N satisfying p. -/
noncomputable def fraction (p : ℕ → Prop) (N : ℕ) : ℝ :=
  ((range N).filter p).card / (N : ℝ)

/-- A set whose successive gaps eventually exceed any fixed bound has density zero. -/
theorem tendsto_fraction_zero_of_gaps {p : ℕ → Prop}
    (hg : ∀ D : ℕ, ∃ T : ℕ, ∀ ⦃a b : ℕ⦄, T ≤ a → a < b → p a → p b → D ≤ b - a) :
    Tendsto (fraction p) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt (2 / ε)
  have hD₀ : 0 < (D : ℝ) := (by positivity : 0 < 2 / ε).trans hD
  have hD₁ : 0 < D := by exact_mod_cast hD₀
  obtain ⟨T, hT⟩ := hg D
  refine ⟨(T + 1) * D, fun N hN => ?_⟩
  let s := (range N).filter p
  let tail := s.filter (T ≤ ·)
  have htail : tail.card * D ≤ N + D := by
    suffices h : (tail ×ˢ range D).card ≤ (range (N + D)).card by simpa using h
    apply card_le_card_of_injOn (fun ab : ℕ × ℕ => ab.1 + ab.2)
    · intro ⟨a, i⟩ h
      have ha := mem_filter.mp (mem_filter.mp (mem_product.mp h).1).1
      have hi := mem_range.mp (mem_product.mp h).2
      apply mem_range.mpr
      have := mem_range.mp ha.1
      dsimp
      omega
    · intro ⟨a, i⟩ ha ⟨b, j⟩ hb hab
      obtain ⟨ha, hi⟩ := mem_product.mp ha
      obtain ⟨hb, hj⟩ := mem_product.mp hb
      obtain ⟨ha, hTa⟩ := mem_filter.mp ha
      obtain ⟨hb, hTb⟩ := mem_filter.mp hb
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      change a + i = b + j at hab
      have he : a = b := by
        rcases lt_trichotomy a b with h | h | h
        · have := hT hTa h (mem_filter.mp ha).2 (mem_filter.mp hb).2
          omega
        · exact h
        · have := hT hTb h (mem_filter.mp hb).2 (mem_filter.mp ha).2
          omega
      exact Prod.ext he (by omega)
  have hprefix : (s.filter (fun i => ¬ T ≤ i)).card ≤ T := by
    suffices h : (s.filter (fun i => ¬ T ≤ i)).card ≤ (range T).card by simpa using h
    exact card_le_card fun i hi => mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hi).2)
  have hs : s.card ≤ tail.card + T := by
    rw [← card_filter_add_card_filter_not (s := s) (T ≤ ·)]
    exact Nat.add_le_add_left hprefix _
  have hsN : s.card * D ≤ 2 * N := by
    have hc := Nat.mul_le_mul_right D hs
    rw [Nat.add_mul] at hc
    rw [Nat.add_mul, one_mul] at hN
    omega
  have hN₀ : 0 < (N : ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.succ_pos T) hD₁).trans_le hN
  change dist ((s.card : ℝ) / (N : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hbound : (s.card : ℝ) / N ≤ 2 / D := by
    rw [div_le_div_iff₀ hN₀ hD₀]
    exact_mod_cast hsN
  exact hbound.trans_lt ((div_lt_iff₀ hD₀).2 (by linarith [(div_lt_iff₀ hε).1 hD]))

/-- The imaginary part at a gap is controlled by the two endpoint real parts. -/
theorem abs_im_pow_sub_le {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ} (hab : a ≤ b) :
    |(z ^ (b - a)).im| ≤ |(z ^ a).re| + |(z ^ b).re| := by
  have norm_pow_one (k : ℕ) : ‖z ^ k‖ = 1 := by simp [norm_pow, hz]
  have hmul : (starRingEnd ℂ) (z ^ a) * z ^ b = z ^ (b - a) := by
    conv_lhs => rw [← Nat.add_sub_of_le hab, pow_add, ← mul_assoc]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_pow_one]
    simp
  rw [← hmul, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  calc
    _ ≤ |(z ^ a).re * (z ^ b).im| + |-(z ^ a).im * (z ^ b).re| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_neg]
      have hi (k : ℕ) : |(z ^ k).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (norm_pow_one k)
      simpa using add_le_add
        (mul_le_mul_of_nonneg_left (hi b) (abs_nonneg (z ^ a).re))
        (mul_le_mul_of_nonneg_right (hi a) (abs_nonneg (z ^ b).re))

/-- A shrinking real-part window eventually contains at most one index per fixed block. -/
theorem eventually_gaps_of_small_re {z : ℂ} (hz : ‖z‖ = 1) {w : ℕ → ℝ}
    (hw : Tendsto w atTop (𝓝 0)) (D : ℕ)
    (him : ∀ d : ℕ, 0 < d → d ≤ D → (z ^ d).im ≠ 0) :
    ∃ T : ℕ, ∀ ⦃a b : ℕ⦄, T ≤ a → a < b →
      |(z ^ (a + 1)).re| ≤ w a → |(z ^ (b + 1)).re| ≤ w b → D < b - a := by
  have h (d : ℕ) (hd : d ∈ Icc 1 D) :
      ∀ᶠ n in atTop, w n < |(z ^ d).im| / 2 :=
    hw.eventually_lt_const (by
      have hd' := mem_Icc.mp hd
      exact half_pos (abs_pos.mpr (him d (by omega) hd'.2)))
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((Finset.eventually_all (Icc 1 D)).mpr h)
  refine ⟨T, fun {a b} hTa hab ha hb => ?_⟩
  by_contra! hD
  have hd : b - a ∈ Icc 1 D := mem_Icc.mpr ⟨by omega, hD⟩
  have hgap := abs_im_pow_sub_le hz (show a + 1 ≤ b + 1 by omega)
  rw [show b + 1 - (a + 1) = b - a by omega] at hgap
  linarith [hT a hTa _ hd, hT b (by omega) _ hd]

/-- Shrinking real-part windows along a non-resonant rotation have density zero. -/
theorem tendsto_fraction_small_re {z : ℂ} (hz : ‖z‖ = 1)
    (him : ∀ d : ℕ, 0 < d → (z ^ d).im ≠ 0) {w : ℕ → ℝ}
    (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fraction (fun n => |(z ^ (n + 1)).re| ≤ w n)) atTop (𝓝 0) := by
  apply tendsto_fraction_zero_of_gaps
  intro D
  obtain ⟨T, hT⟩ := eventually_gaps_of_small_re hz hw D (fun d hd _ => him d hd)
  refine ⟨T, ?_⟩
  intro a b ha hab hp hq
  exact (hT ha hab hp hq).le

/-- The complement of a set of natural density zero has natural density one. -/
theorem tendsto_fraction_one_of_not {p : ℕ → Prop}
    (hzero : Tendsto (fraction (fun n => ¬ p n)) atTop (𝓝 0)) :
    Tendsto (fraction p) atTop (𝓝 1) := by
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := hone.sub hzero
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  let _ : DecidablePred p := fun n => Classical.propDecidable (p n)
  let _ : DecidablePred (fun n => ¬ p n) := fun n => Classical.propDecidable (¬ p n)
  have hc : ((range N).filter p).card + ((range N).filter fun n => ¬ p n).card = N := by
    simpa only [card_range] using card_filter_add_card_filter_not (s := range N) p
  have hadd : fraction p N + fraction (fun n => ¬ p n) N = 1 := by
    unfold fraction
    rw [← add_div, ← Nat.cast_add, hc]
    exact div_self (by exact_mod_cast hN.ne')
  exact (sub_eq_iff_eq_add.mpr hadd.symm)

end RotationSparsity
