import A336744TwoDigit
import A336744Prime

/-!
Credit: AI agents by Baris Ari (@barislabs)

An affine two-digit 2-cycle gives a new residue class in the prime branch.
Base 120 has no two-digit 2-cycle but admits a longer explicit cycle.
-/

namespace OMA.A336744TwoDigit

open OMA.S_oeis_a336744

/-- An explicit two-digit cycle for every base 125*t + 85. -/
theorem cycle_125_85 (t : ℕ) :
    ∃ m n, TwoDigitCycle (125 * t + 85) m n := by
  refine ⟨_, _, of_digits (x := 74 * t + 51) (y := 32 * t + 22)
    (u := 36 * t + 25) (v := 52 * t + 36) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals first | omega | ring

/-- The new class supplies a periodic point other than 1. -/
theorem periodic_of_new_residue {b : ℕ} (h : b % 125 = 85) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  have hb : 125 * (b / 125) + 85 = b := by rw [← h, Nat.add_comm, Nat.mod_add_div]
  obtain ⟨m, n, hm, -, -, -, -, hmn, hnm⟩ := hb ▸ cycle_125_85 (b / 125)
  have hb₂ : 2 ≤ b := by omega
  exact ⟨m, by omega, by omega, 2, by decide, by simpa [Nat.iterate, hmn] using hnm⟩

/-- This infinite even subprogression is disjoint from all seven earlier classes. -/
theorem outside_old_family (t : ℕ) :
    let b := 295753250 * t + 210
    100 < b ∧ Even b ∧ b % 125 = 85 ∧ ¬ A336744Prime.HasCycleResidue b ∧
      ∃ m n, TwoDigitCycle b m n := by
  dsimp
  have hmod (m : ℕ) (hm : m ∣ 295753250) :
      (295753250 * t + 210) % m = 210 % m := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_right _ _)),
      zero_add, Nat.mod_mod]
  refine ⟨by omega, ⟨147876625 * t + 105, by omega⟩, ?_, ?_, ?_⟩
  · rw [hmod 125 (by decide)]
  · unfold A336744Prime.HasCycleResidue
    rw [hmod 17 (by decide), hmod 53 (by decide), hmod 65 (by decide), hmod 101 (by decide)]
    decide
  · have hb : 125 * (2366026 * t + 1) + 85 = 295753250 * t + 210 := by ring
    exact hb ▸ cycle_125_85 (2366026 * t + 1)

/-- At least one prime case beyond the previous coverage lies on the new progression. -/
theorem is_prime_example : (210 ^ 2 + 1 : ℕ).Prime := by norm_num

/-- The progression's step is coprime to the initial value of b² + 1. -/
theorem coprime_outside_progression : Nat.Coprime 295753250 (210 ^ 2 + 1) := by decide

/-- Check the return via the quotient and remainder of the first digit-square sum. -/
private def returns_in_two_digits (b x y : ℕ) : Bool :=
  let n := x ^ 2 + y ^ 2
  let v := n / b
  let u := n % b
  decide (y < v ∧ v < b ∧ u ^ 2 + v ^ 2 = x + b * y)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
/-- Finite arithmetic certificate covering every possible first digit pair in base 120. -/
private theorem no_return_120 :
    ∀ y x : Fin 120, returns_in_two_digits 120 x y = false := by
  decide +kernel

/-- A two-digit 2-cycle cannot settle the prime case at base 120. -/
theorem no_two_digit_cycle_120 : ¬ ∃ m n, TwoDigitCycle 120 m n := by
  rintro ⟨m, n, hmb, hm₂, -, hn₂, hmn, h₁, h₂⟩
  let x := m % 120
  let y := m / 120
  let u := n % 120
  let v := n / 120
  have hx : x < 120 := Nat.mod_lt _ (by decide)
  have hy : 0 < y := Nat.div_pos hmb (by decide)
  have hyb : y < 120 := (Nat.div_lt_iff_lt_mul (by decide)).2 hm₂
  have hvb : v < 120 := (Nat.div_lt_iff_lt_mul (by decide)).2 hn₂
  have hu : u < 120 := Nat.mod_lt _ (by decide)
  have hv : 0 < v := hy.trans_le (Nat.div_le_div_right hmn.le)
  have hm : x + 120 * y = m := Nat.mod_add_div _ _
  have hn : u + 120 * v = n := Nat.mod_add_div _ _
  rw [← hm, ssq_two (by decide) hx hy hyb] at h₁
  rw [← hn, ssq_two (by decide) hu hv hvb, ← hm] at h₂
  have hyv : y < v := by
    by_contra! h
    have hEq : y = v := (Nat.div_le_div_right hmn.le).antisymm h
    have hxu : x ≤ u := by rw [hEq] at hm; omega
    have hle : x ^ 2 + y ^ 2 ≤ u ^ 2 + v ^ 2 := by rw [hEq]; gcongr
    omega
  have hreturn : returns_in_two_digits 120 x y = true := by
    simpa [returns_in_two_digits, h₁, u, v] using And.intro hyv (And.intro hvb h₂)
  exact Bool.false_ne_true ((no_return_120 ⟨y, hyb⟩ ⟨x, hx⟩).symm.trans hreturn)

/-- Peel off one digit when evaluating a concrete orbit. -/
private theorem ssq_step {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    Ssq b n = (n % b) ^ 2 + Ssq b (n / b) := by
  simp [Ssq, Nat.digits_of_two_le_of_pos hb hn]

/-- Zero has digit-square sum zero. -/
private theorem ssq_zero (b : ℕ) : Ssq b 0 = 0 := by simp [Ssq]

/-- Base 120 has an explicit longer orbit that supplies the periodic witness. -/
theorem periodic_120 : ∃ m : ℕ, m ≠ 1 ∧ PerPt 120 m := by
  refine ⟨3620, by decide, by decide, 18, by decide, ?_⟩
  norm_num [Nat.iterate, ssq_step, ssq_zero]

/-- Base 120 was in the prime-branch residual after adding the new family. -/
theorem base_120_conditions :
    (120 ^ 2 + 1 : ℕ).Prime ∧ ¬ A336744Prime.HasCycleResidue 120 ∧ 120 % 125 ≠ 85 := by
  constructor
  · norm_num
  · unfold A336744Prime.HasCycleResidue
    decide

/-- The residual prime branch after the eighth progression and the base 120 witness. -/
def Remaining : Prop :=
  ∀ b : ℕ, 100 < b → Even b → (b ^ 2 + 1).Prime → ¬ A336744Prime.HasCycleResidue b →
    b % 125 ≠ 85 → b ≠ 120 → ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- The exact local prime reduction is equivalent to this smaller residual statement. -/
theorem prime_branch_iff : OMA.R_oeis_a336744_R1_H2_R1.H2 ↔ Remaining := by
  rw [A336744Prime.prime_branch_iff]
  constructor
  · intro h b hb he hp hold _ _
    exact h b hb he hp hold
  · intro h b hb he hp hold
    by_cases hnew : b % 125 = 85
    · exact periodic_of_new_residue hnew
    by_cases hb120 : b = 120
    · subst b
      exact periodic_120
    exact h b hb he hp hold hnew hb120

end OMA.A336744TwoDigit

#print axioms OMA.A336744TwoDigit.cycle_125_85
#print axioms OMA.A336744TwoDigit.outside_old_family
#print axioms OMA.A336744TwoDigit.is_prime_example
#print axioms OMA.A336744TwoDigit.coprime_outside_progression
#print axioms OMA.A336744TwoDigit.no_two_digit_cycle_120
#print axioms OMA.A336744TwoDigit.periodic_120
#print axioms OMA.A336744TwoDigit.base_120_conditions
#print axioms OMA.A336744TwoDigit.prime_branch_iff
