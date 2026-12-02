import OMAReductions.R_oeis_a275169_R1_H2_R1
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# The prime norm step for A275169

Apply the pigeonhole principle to the values of `a + t*b` modulo `p`
with both coordinates between 0 and the integer square root of `p`.
If `t^2 = -2`, the norm of a nonzero difference is a multiple of `p`
strictly between 0 and `3*p`. When it is `2*p`, the first coordinate
is even and division by the norm of √(-2) gives a representation of `p`.

Credit: AI agents by Baris Ari (@barislabs)
-/

namespace A275169

/-- Bounding both coordinates bounds the square of their difference. -/
private theorem difference_sq_le {k : ℕ} (a b : Fin (k + 1)) :
    ((a.val : ℤ) - b.val) ^ 2 ≤ (k : ℤ) ^ 2 := by
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (Int.natCast_nonneg k), abs_le]
  have ha : (a.val : ℤ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ a.isLt)
  have hb : (b.val : ℤ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ b.isLt)
  omega

/-- Every prime for which -2 is a square modulo the prime is a norm. -/
theorem prime_norm {p : ℕ} (hp : p.Prime) (ht : IsSquare (-2 : ZMod p)) :
    ∃ y z : ℕ, p = 2 * y ^ 2 + z ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨t, ht⟩ := (isSquare_iff_exists_sq _).mp ht
  let k := p.sqrt
  have hk : k ^ 2 < p := lt_of_le_of_ne (Nat.sqrt_le' p) fun he =>
    Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (he.symm ▸ hp)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    simpa [ZMod.card, pow_two, k] using Nat.lt_succ_sqrt' p
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun w : Fin (k + 1) × Fin (k + 1) => (w.1.val : ZMod p) + t * w.2.val) hcard
  let u : ℤ := (a.val : ℤ) - a'.val
  let v : ℤ := (b.val : ℤ) - b'.val
  have huv : (u : ZMod p) = -t * (v : ZMod p) := by
    change (a.val : ZMod p) + t * b.val = (a'.val : ZMod p) + t * b'.val at he
    dsimp [u, v]
    push_cast
    linear_combination he
  let N : ℕ := 2 * v.natAbs ^ 2 + u.natAbs ^ 2
  have hN : (N : ℤ) = 2 * v ^ 2 + u ^ 2 := by
    simp [N, sq_abs]
  have hdiv : p ∣ N := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← Int.cast_natCast, hN]
    push_cast
    rw [huv, mul_pow, neg_sq, ← ht]
    ring
  have hpos : 0 < N := by
    by_contra! h
    have h0 : (N : ℤ) = 0 := by exact_mod_cast (Nat.eq_zero_of_le_zero h)
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have ha : a = a' := Fin.ext (by dsimp [u] at hu; exact_mod_cast sub_eq_zero.mp hu)
    have hb : b = b' := Fin.ext (by dsimp [v] at hv; exact_mod_cast sub_eq_zero.mp hv)
    exact hne (Prod.ext ha hb)
  have hlt : N < 3 * p := by
    have hp' : (k : ℤ) ^ 2 < p := by exact_mod_cast hk
    have h : (N : ℤ) < 3 * (p : ℤ) :=
      calc
        (N : ℤ) = 2 * v ^ 2 + u ^ 2 := hN
        _ ≤ 3 * (k : ℤ) ^ 2 := by
          linarith [difference_sq_le a a', difference_sq_le b b']
        _ < 3 * (p : ℤ) := by linarith
    exact_mod_cast h
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hpos
  have hq3 : q < 3 := (Nat.mul_lt_mul_left hp.pos).mp (hq ▸ by
    simpa [mul_comm 3 p] using hlt)
  have hq12 : q = 1 ∨ q = 2 := by omega
  rcases hq12 with rfl | rfl
  · exact ⟨v.natAbs, u.natAbs, by simpa [N] using hq.symm⟩
  · have hu : Even u.natAbs := by
      have hsq : Even (u.natAbs ^ 2) := by
        rw [even_iff_two_dvd]
        dsimp [N] at hq
        exact ⟨p - v.natAbs ^ 2, by omega⟩
      exact (Nat.even_pow' (by decide : (2 : ℕ) ≠ 0)).mp hsq
    obtain ⟨a, ha⟩ := (even_iff_two_dvd.mp hu)
    refine ⟨a, v.natAbs, ?_⟩
    dsimp [N] at hq
    rw [ha] at hq
    nlinarith only [hq]

/-- The prime hypothesis of the A275169 tail reduction follows by quadratic reciprocity. -/
theorem split_prime_norm (p : ℕ) (hp : p.Prime) (hs : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ y z : ℕ, p = 2 * y ^ 2 + z ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  exact prime_norm hp ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr hs)

end A275169

/-- The split primes are represented by the binary norm. -/
theorem OMA.solution : OMA.R_oeis_a275169_R1_H2_R1.H1 :=
  A275169.split_prime_norm
