import Mathlib.NumberTheory.LucasPrimality
import A336744Longer

/-!
Credit: AI agents by Baris Ari (@barislabs)

A Lucas certificate supplies a second prime value for the criterion
b = 31 * 2^k, b ≡ 7 modulo nine. Repeated squaring checks the three
required residues directly in the kernel.
-/

namespace OMA.A336744PrimeWitness

/-- Repeated squaring keeps each intermediate result in the residue ring. -/
private def squareIter {n : ℕ} : ℕ → ZMod n → ZMod n
  | 0, a => a
  | k + 1, a => squareIter k (a * a)

/-- Repeating squaring k times raises the input to the exponent 2^k. -/
private theorem squareIter_eq_pow {n : ℕ} (k : ℕ) (a : ZMod n) :
    squareIter k a = a ^ (2 ^ k : ℕ) := by
  induction k generalizing a with
  | zero => simp [squareIter]
  | succ k ih => rw [squareIter, ih, ← pow_two, ← pow_mul, pow_succ']

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
/-- The Lucas witness 3 proves primality at the base 31*2^284. -/
theorem prime_large_base : ((31 * 2 ^ 284) ^ 2 + 1 : ℕ).Prime := by
  let p : ℕ := (31 * 2 ^ 284) ^ 2 + 1
  have hp : p - 1 = 31 ^ 2 * 2 ^ 568 := by decide
  apply lucas_primality p (3 : ZMod p)
  · rw [hp, pow_mul, ← squareIter_eq_pow]
    decide +kernel
  · intro q hq hd
    rw [hp] at hd
    rcases hq.dvd_mul.mp hd with h31 | h2
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq (by decide) h31
      rw [show (p - 1) / 31 = 31 * 2 ^ 568 by decide, pow_mul, ← squareIter_eq_pow]
      decide +kernel
    · obtain rfl := Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two h2
      rw [show (p - 1) / 2 = 31 ^ 2 * 2 ^ 567 by decide, pow_mul, ← squareIter_eq_pow]
      decide +kernel

set_option exponentiation.threshold 1000 in
/-- The larger prime case was outside all eight residue classes and is solved by the invariant. -/
theorem large_prime_case :
    let b : ℕ := 31 * 2 ^ 284
    100 < b ∧ Even b ∧ (b ^ 2 + 1).Prime ∧ ¬ A336744Prime.HasCycleResidue b ∧
      b % 125 ≠ 85 ∧ b ≠ 120 ∧
      ∃ m : ℕ, m ≠ 1 ∧ OMA.S_oeis_a336744.PerPt b m := by
  refine ⟨by decide, by decide, prime_large_base, ?_, by decide, by decide,
    A336744Longer.periodic_of_31_mul_two_pow 284 (by decide)⟩
  unfold A336744Prime.HasCycleResidue
  decide

end OMA.A336744PrimeWitness

#print axioms OMA.A336744PrimeWitness.prime_large_base
#print axioms OMA.A336744PrimeWitness.large_prime_case
