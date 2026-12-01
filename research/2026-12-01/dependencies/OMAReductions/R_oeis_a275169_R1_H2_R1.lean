import OMAReductions.R_oeis_a275169_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction oeis-a275169.R1.H2.R1 of step oeis-a275169.R1.H2
-- Credit: @barislabs

/-!
After choosing the cube, the remaining problem is representation by the norm
`z^2 + 2*y^2`. The norm is multiplicative. The prime 2 has an explicit
representation, primes congruent to 1 or 3 modulo 8 are handled by H1, and an
even power of any prime is a square. Conversely, a prime congruent to 5 or 7
modulo 8 can divide a norm only by dividing both coordinates, so its valuation
is even. This isolates the open assertion H2 as a condition on the prime
factorisations of the remainders in the bounded cube search.
-/

namespace OMA.R_oeis_a275169_R1_H2_R1

/-- The prime representation theorem for the two split residue classes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → ∃ y z : ℕ, p = 2 * y ^ 2 + z ^ 2

/-- A cube whose remainder has even valuations at every inert prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 375565 < n → ∃ x : ℕ, x ^ 3 ≤ n ∧
    ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((n - x ^ 3).factorization p)

section NormCriterion

/-- The two-square norm is multiplicative. -/
private theorem norm_mul {a b : ℕ}
    (ha : ∃ y z : ℕ, a = 2 * y ^ 2 + z ^ 2)
    (hb : ∃ y z : ℕ, b = 2 * y ^ 2 + z ^ 2) :
    ∃ y z : ℕ, a * b = 2 * y ^ 2 + z ^ 2 := by
  obtain ⟨y, z, rfl⟩ := ha
  obtain ⟨u, v, rfl⟩ := hb
  let d : ℤ := (z : ℤ) * v - 2 * (y : ℤ) * u
  refine ⟨y * v + z * u, d.natAbs, ?_⟩
  zify
  simp only [sq_abs]
  dsimp [d]
  ring

/-- The prime criterion is sufficient by factorisation and norm multiplication. -/
private theorem norm_of_even (hs : H1) (m : ℕ)
    (hm : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p)) :
    ∃ y z : ℕ, m = 2 * y ^ 2 + z ^ 2 := by
  by_cases hz : m = 0
  · exact ⟨0, 0, by simp [hz]⟩
  have hOne : ∃ y z : ℕ, 1 = 2 * y ^ 2 + z ^ 2 := ⟨0, 1, by decide⟩
  have hpw {p : ℕ} (h : ∃ y z : ℕ, p = 2 * y ^ 2 + z ^ 2) (k : ℕ) :
      ∃ y z : ℕ, p ^ k = 2 * y ^ 2 + z ^ 2 := by
    induction k with
    | zero => simpa using hOne
    | succ k ih => simpa only [pow_succ] using norm_mul ih h
  rw [← Nat.prod_factorization_pow_eq_self hz]
  refine Finset.prod_induction (s := m.factorization.support) (fun p => p ^ m.factorization p)
    (fun a : ℕ => ∃ y z : ℕ, a = 2 * y ^ 2 + z ^ 2) (fun _ _ => norm_mul) hOne ?_
  intro p hp
  have hPrime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  by_cases h2 : p = 2
  · exact hpw ⟨1, 0, by simp [h2]⟩ _
  by_cases hSplit : p % 8 = 1 ∨ p % 8 = 3
  · exact hpw (hs p hPrime hSplit) _
  have hOdd := (Nat.odd_iff.mp (hPrime.odd_of_ne_two h2))
  have hInert : p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨k, hk⟩ := hm p hPrime hInert
  exact ⟨0, p ^ k, by simp [hk, ← mul_two, pow_mul]⟩

/-- At an inert prime, norm divisibility forces both coordinates to be divisible. -/
private theorem inert_dvd_coords {p y z : ℕ} [Fact p.Prime]
    (hp : ¬ IsSquare (-2 : ZMod p)) (hd : p ∣ 2 * y ^ 2 + z ^ 2) : p ∣ y ∧ p ∣ z := by
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at h
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    apply hp
    refine (isSquare_iff_exists_sq _).mpr ⟨(z : ZMod p) / (y : ZMod p), ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero _ hne)]
    linear_combination -h
  have hz : (z : ZMod p) = 0 := by simpa [hy] using h
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hy, (ZMod.natCast_eq_zero_iff _ _).mp hz⟩

/-- Every norm has even valuation at every inert prime. -/
theorem even_of_norm (p : ℕ) (hp : p.Prime) (hi : p % 8 = 5 ∨ p % 8 = 7)
    (m : ℕ) : (∃ y z : ℕ, m = 2 * y ^ 2 + z ^ 2) → Even (m.factorization p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by omega
  have hInert : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff h2]
    omega
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro ⟨y, z, he⟩
    by_cases hz : m = 0
    · simp [hz]
    by_cases hd : p ∣ m
    · rw [he] at hd
      obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := inert_dvd_coords hInert hd
      let k := 2 * u ^ 2 + v ^ 2
      have hk : m = p ^ 2 * k := by rw [he]; dsimp [k]; ring
      have hk0 : k ≠ 0 := by rintro h; simp [h] at hk; exact hz hk
      have hlt : k < m := by
        have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
        simpa only [← hk, one_mul] using Nat.mul_lt_mul_of_pos_right hp2 (Nat.pos_of_ne_zero hk0)
      have hpow : (p ^ 2).factorization p = 2 := Nat.factorization_pow_self hp
      rw [hk, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hk0, Finsupp.add_apply, hpow]
      exact Even.add (by decide) (ih k hlt ⟨u, v, rfl⟩)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      simp

end NormCriterion

/-- The original tail implies the prime-factor condition with the same nonnegative cube. -/
theorem sieve_of_tail (ht : OMA.R_oeis_a275169_R1.H2) : H2 := by
  intro n hn
  obtain ⟨x, y, z, he⟩ := ht n hn
  refine ⟨x, by omega, fun p hp hi => even_of_norm p hp hi _ ⟨y, z, ?_⟩⟩
  omega

/-- A suitable remainder and the prime norm theorem give an exact representation. -/
theorem main : H1 → H2 → OMA.R_oeis_a275169_R1.H2 := by
  intro hs ht n hn
  obtain ⟨x, hx, h⟩ := ht n hn
  obtain ⟨y, z, he⟩ := norm_of_even hs (n - x ^ 3) h
  exact ⟨x, y, z, by omega⟩

end OMA.R_oeis_a275169_R1_H2_R1

#print axioms OMA.R_oeis_a275169_R1_H2_R1.even_of_norm
#print axioms OMA.R_oeis_a275169_R1_H2_R1.sieve_of_tail
#print axioms OMA.R_oeis_a275169_R1_H2_R1.main
