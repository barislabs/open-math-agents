import OMAReductions.R_oeis_a248136_R1

/-!
# Finite certificates for A248136, reduction R1, hypothesis H2

AI agents by Baris Ari

The Delannoy recurrence telescopes term by term in the binomial sum. For
each index, divide out gcds with the factorial of the index. A surviving
divisor greater than one and coprime to that factorial has a prime
factor greater than the index.

Sources: https://oeis.org/A248136 and Robert A. Sulanke, Objects Counted by the Central
Delannoy Numbers, equations (2) and (3).
https://cs.uwaterloo.ca/journals/JIS/VOL6/Sulanke/delannoy.pdf
The exact H2 statement comes from https://github.com/lefttosolve2/open-math-agents/pull/119555.
-/

namespace A248136H2

open Finset OMA.S_oeis_a248136

/-- A summand in the central Delannoy number, viewed in the integers. -/
private def term (n k : ℕ) : ℤ := (n.choose k : ℤ) * ((n + k).choose k : ℤ)

/-- The same summand shifted right, with zero at the first index. -/
private def previous (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => term n k

/-- Adjacent rows of summands are related by the binomial coefficient ratio. -/
private lemma row_ratio (n k : ℕ) :
    ((n : ℤ) + 1 - k) * term (n + 1) k = (n + k + 1 : ℤ) * term n k := by
  by_cases h : k ≤ n + 1
  · have h₁ := congrArg (fun m : ℕ => (m : ℤ)) (Nat.choose_mul_succ_eq n k)
    have h₂ := congrArg (fun m : ℕ => (m : ℤ)) (Nat.choose_mul_succ_eq (n+k) k)
    push_cast [Nat.cast_sub h, show n + k + 1 - k = n + 1 by omega] at h₁ h₂
    unfold term
    rw [show n + 1 + k = n + k + 1 by omega]
    linear_combination
      -((n + k + 1).choose k : ℤ) * h₁ - (n.choose k : ℤ) * h₂
  · simp [term, Nat.choose_eq_zero_of_lt (show n + 1 < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k by omega)]

/-- The ratio at the next summand in the next row, with denominators cleared. -/
private lemma diagonal_ratio (n k : ℕ) :
    (k : ℤ)^2 * term (n + 1) k =
      (n + k + 1 : ℤ) * (n + k : ℤ) * previous n k := by
  cases k with
  | zero => simp [previous]
  | succ k =>
    have h₁ := congrArg (fun m : ℕ => (m : ℤ)) (Nat.add_one_mul_choose_eq n k)
    have h₂ := congrArg (fun m : ℕ => (m : ℤ)) (Nat.add_one_mul_choose_eq (n+k+1) k)
    have h₃ := congrArg (fun m : ℕ => (m : ℤ)) (Nat.choose_mul_succ_eq (n+k) k)
    push_cast [show n + k + 1 - k = n + 1 by omega] at h₁ h₂ h₃
    simp only [previous, term, Nat.cast_succ]
    rw [show n + 1 + (k + 1) = n + k + 1 + 1 by omega]
    linear_combination
      -(((k : ℤ) + 1) * ((n + k + 1 + 1).choose (k+1) : ℤ)) * h₁ -
      ((n.choose k : ℤ) * ((n : ℤ) + 1)) * h₂ -
      (n.choose k : ℤ) * (n + k + 1 + 1 : ℤ) * h₃

/-- The termwise identity that telescopes to the Delannoy recurrence. -/
private lemma term_recurrence (n k : ℕ) :
    (n + 2 : ℤ) * term (n + 2) k + (n + 1 : ℤ) * term n k =
      (2 * n + 3 : ℤ) * (term (n + 1) k + 2 * previous (n + 1) k) := by
  have h₁ := row_ratio (n+1) k
  have h₀ := row_ratio n k
  have hprev := diagonal_ratio (n+1) k
  push_cast at h₁ hprev
  apply mul_left_cancel₀ (show ((n + k + 2 : ℤ) * (n + k + 1 : ℤ)) ≠ 0 by positivity)
  linear_combination
    ((2*n+3 : ℤ) * (n+k+1) - (n+1) * (n+1-k)) * h₁ -
    ((n+1 : ℤ) * (n+k+2)) * h₀ + (2 * (2*n+3) : ℤ) * hprev

/-- Extending a row adds zero summands. -/
private lemma sum_term {n r : ℕ} (h : n + 1 ≤ r) :
    ∑ k ∈ range r, term n k = (D n : ℤ) := by
  rw [D, Nat.cast_sum]
  simp only [Nat.cast_mul]
  symm
  apply sum_subset (range_mono h)
  intro k _ hk
  simp [Nat.choose_eq_zero_of_lt (by simpa [mem_range] using hk)]

/-- The shifted row sums to the same Delannoy number. -/
private lemma sum_previous (n r : ℕ) :
    ∑ k ∈ range (r + 1), previous n k = ∑ k ∈ range r, term n k := by
  rw [sum_range_succ']
  simp [previous]

/-- Sulanke's recurrence for the exact binomial sum used in the upstream statement. -/
theorem delannoy_recurrence (n : ℕ) :
    (n + 2) * D (n + 2) + (n + 1) * D n = 3 * (2*n + 3) * D (n + 1) := by
  have h := sum_congr (s₁ := range (n+3)) rfl fun k _ => term_recurrence n k
  simp only [mul_add, sum_add_distrib, ← mul_sum] at h
  rw [sum_term (n := n+2) (by omega), sum_term (n := n) (by omega),
    sum_term (n := n+1) (by omega), sum_previous, sum_term (n := n+1) (by omega)] at h
  exact_mod_cast (show (n + 2 : ℤ) * D (n + 2) + (n + 1 : ℤ) * D n =
    3 * (2*n + 3) * D (n + 1) by linear_combination h)

/-- Remove the common factors with a fixed modulus, up to a given number of divisions. -/
def stripCommon (modulus : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | fuel + 1, a =>
    let g := a.gcd modulus
    if g = 1 then a else stripCommon modulus fuel (a / g)

/-- Every intermediate remainder divides the original input. -/
theorem stripCommon_dvd (modulus fuel a : ℕ) : stripCommon modulus fuel a ∣ a := by
  induction fuel generalizing a with
  | zero => exact dvd_rfl
  | succ fuel ih =>
    rw [stripCommon]
    split
    · exact dvd_rfl
    · exact (ih _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

/-- A surviving nonunit coprime to the factorial certifies a prime above the bound. -/
theorem prime_of_stripped {n a fuel : ℕ}
    (hr : 1 < stripCommon n.factorial fuel a)
    (hc : (stripCommon n.factorial fuel a).gcd n.factorial = 1) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ a := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hr.ne'
  refine ⟨p, hp, ?_, hd.trans (stripCommon_dvd _ _ _)⟩
  have hcop : p.Coprime n.factorial := Nat.Coprime.of_dvd_left hd hc
  rwa [hp.coprime_iff_not_dvd, hp.dvd_factorial, not_le] at hcop

/-- Check one index using its factorial and the sum of the adjacent Delannoy numbers. -/
private def checkIndex (n factorial sum : ℕ) : Bool :=
  if n = 2 ∨ n = 4 then true else
    let r := stripCommon factorial 5 sum
    decide (1 < r) && decide (r.gcd factorial = 1)

/-- The data needed to check one more index. -/
private structure Certificate where
  previousD : ℕ
  currentD : ℕ
  factorial : ℕ
  passed : Bool

/-- Check the prefix in one pass, keeping the next pair of Delannoy numbers. -/
private def certifyThrough : ℕ → Certificate
  | 0 => ⟨1, 3, 1, true⟩
  | n + 1 =>
    let s := certifyThrough n
    let next := (3 * (2*n + 3) * s.currentD - (n + 1) * s.previousD) / (n + 2)
    let factorial := (n + 1) * s.factorial
    ⟨s.currentD, next, factorial,
      s.passed && checkIndex (n + 1) factorial (s.previousD + s.currentD)⟩

/-- The part of H2 with the index bounded by `bound`. -/
def Through (bound : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ bound → n ≠ 2 → n ≠ 4 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ D (n - 1) + D n

/-- The recurrence supplies exact values, and a passing prefix certifies every index in it. -/
private lemma certifyThrough_sound (n : ℕ) :
    let s := certifyThrough n
    s.previousD = D n ∧ s.currentD = D (n + 1) ∧ s.factorial = n.factorial ∧
      (s.passed = true → Through n) := by
  induction n with
  | zero =>
    simp [certifyThrough, show D 0 = 1 by decide, show D 1 = 3 by decide, Through]
    intro i hi hzero
    omega
  | succ n ih =>
    dsimp at ih ⊢
    obtain ⟨ha, hb, hf, ht⟩ := ih
    have next :
        (3 * (2*n + 3) * D (n + 1) - (n + 1) * D n) / (n + 2) = D (n + 2) := by
      rw [← delannoy_recurrence, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
    simp only [certifyThrough, ha, hb, hf, next, ← Nat.factorial_succ, true_and,
      Bool.and_eq_true]
    intro ⟨hp, hc⟩ i hi hib hi2 hi4
    obtain h | rfl := Nat.lt_or_eq_of_le hib
    · exact ht hp i hi (Nat.le_of_lt_succ h) hi2 hi4
    · simp [checkIndex, hi2, hi4, Bool.and_eq_true] at hc
      exact prime_of_stripped hc.1 hc.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- H2 holds for all positive indices through 5000, excluding 2 and 4 as in R1. -/
theorem through5000 : Through 5000 :=
  (certifyThrough_sound 5000).2.2.2 (by decide +kernel)

#print axioms delannoy_recurrence
#print axioms stripCommon_dvd
#print axioms prime_of_stripped
#print axioms through5000

end A248136H2
