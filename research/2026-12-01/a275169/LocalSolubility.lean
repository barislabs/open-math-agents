import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Local solubility for OEIS A275169

Over an odd prime field, each of the sets of squares and shifted twice-squares has
more than half the field. Modulo each prime other than 3 we can use a cube variable
equal to 1. At 3 we use a square variable equal to 1 and the fact that cubing is
the identity. In either case the derivative in the chosen variable is a unit.
Lifting and the Chinese remainder theorem then give every residue for every
positive modulus. Increasing the final square variable gives exact representations
arbitrarily far out in each residue class.
-/

namespace A275169

/-- Every value over an odd prime field is a sum of a square and twice a square. -/
private theorem binary_mod_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (r : ZMod p) :
    ∃ y z : ZMod p, 2 * y ^ 2 + z ^ 2 = r := by
  have hp' := (Fact.out : p.Prime)
  have : NeZero p := ⟨hp'.ne_zero⟩
  have hodd := hp'.odd_of_ne_two hp
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun hd =>
      hp ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp'.ne_one)
    exact fun hz => h ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz))
  let s (i : Fin (p / 2 + 1)) : ZMod p := (i.val : ZMod p) ^ 2
  have hs : Function.Injective s := by
    intro i j hij
    change (i.val : ZMod p) ^ 2 = (j.val : ZMod p) ^ 2 at hij
    have hi := i.isLt
    have hj := j.isLt
    obtain ⟨k, hk⟩ := hodd
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hij with h | h
    · exact Fin.ext (by
        simpa [ZMod.val_natCast_of_lt (show i.val < p by omega),
          ZMod.val_natCast_of_lt (show j.val < p by omega)] using congrArg ZMod.val h)
    · have hz : ((i.val + j.val : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, h, neg_add_cancel]
      have hsum := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz)
        (show i.val + j.val < p by omega)
      exact Fin.ext (by omega)
  have ht : Function.Injective (fun i => r - 2 * s i) := by
    intro i j h
    exact hs (mul_left_cancel₀ htwo (sub_right_inj.mp h))
  have hcard : Fintype.card (ZMod p) <
      Fintype.card (Fin (p / 2 + 1) ⊕ Fin (p / 2 + 1)) := by
    simp [ZMod.card]
    omega
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (Sum.elim s fun i => r - 2 * s i) hcard
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (hne (congrArg Sum.inl (hs he))).elim
    | inr j =>
      change s i = r - 2 * s j at he
      exact ⟨j.val, i.val, by change 2 * s j + s i = r; linear_combination he⟩
  | inr i =>
    cases j with
    | inl j =>
      change r - 2 * s i = s j at he
      exact ⟨i.val, j.val, by change 2 * s i + s j = r; linear_combination -he⟩
    | inr j => exact (hne (congrArg Sum.inr (ht he))).elim

/-- Lift one variable of a cubic or square when the derivative is nonzero mod the prime. -/
private theorem lift {p : ℕ} [Fact p.Prime] (a b c n v : ℕ)
    (hv : a * v ^ 3 + b * v ^ 2 + c ≡ n [MOD p])
    (hu : ((3 * a * v ^ 2 + 2 * b * v : ℕ) : ZMod p) ≠ 0) (k : ℕ) :
    ∃ w : ℕ, w ≡ v [MOD p] ∧ a * w ^ 3 + b * w ^ 2 + c ≡ n [MOD p ^ k] := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  cases k with
  | zero => exact ⟨v, Nat.ModEq.refl _, by simpa using Nat.modEq_one⟩
  | succ k =>
    induction k with
    | zero => exact ⟨v, Nat.ModEq.refl _, by simpa using hv⟩
    | succ k ih =>
      obtain ⟨w, hw, he⟩ := ih
      let M : ℕ := p ^ (k + 1)
      let d : ℕ := 3 * a * w ^ 2 + 2 * b * w
      have hd : (d : ZMod p) ≠ 0 := by
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr
          (((hw.pow 2).mul_left (3 * a)).add (hw.mul_left (2 * b)))]
        exact hu
      obtain ⟨q, hq⟩ := (Int.natCast_modEq_iff.mpr he).dvd
      push_cast at hq
      let t : ℕ := ((q : ZMod p) / (d : ZMod p)).val
      have ht : (((d : ℤ) * (t : ℤ)) : ZMod p) = (q : ZMod p) := by
        push_cast
        rw [show (t : ZMod p) = (q : ZMod p) / (d : ZMod p) from ZMod.natCast_zmod_val _]
        exact mul_div_cancel₀ _ hd
      have hq' : (p : ℤ) ∣ q - (d : ℤ) * t :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub ((d : ℤ) * t) q p).mp
          (by simpa only [Int.cast_mul] using ht)
      have hm : p ∣ M := dvd_pow_self _ (Nat.succ_ne_zero k)
      refine ⟨w + M * t, ?_, Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ?_)⟩
      · simpa using hw.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm t))
      · rw [show p ^ (k + 1 + 1) = M * p from pow_succ p (k + 1)]
        push_cast
        let e : ℤ := 3 * a * w * t ^ 2 + b * t ^ 2 + a * M * t ^ 3
        refine ((mul_dvd_mul_left (M : ℤ)
          (dvd_sub hq' (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hm) e))).trans ?_)
        apply dvd_of_eq
        symm
        change (n : ℤ) - ((a : ℤ) * (w + (M : ℤ) * t) ^ 3 +
          (b : ℤ) * (w + (M : ℤ) * t) ^ 2 + c) = (M : ℤ) * (q - (d : ℤ) * t - M * e)
        dsimp [d, e]
        change (n : ℤ) - (a * (w : ℤ) ^ 3 + b * (w : ℤ) ^ 2 + c) = (M : ℤ) * q at hq
        linear_combination hq

/-- The form hits every residue modulo a prime power. -/
private theorem prime_pow {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    ∃ x y z : ℕ, x ^ 3 + 2 * y ^ 2 + z ^ 2 ≡ n [MOD p ^ k] := by
  let : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h3 : p = 3
  · subst p
    let x : ZMod 3 := (n : ZMod 3) - 1
    have h : 0 * 1 ^ 3 + 1 * 1 ^ 2 + x.val ^ 3 ≡ n [MOD 3] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      simp [ZMod.pow_card (p := 3) x, x]
    have hu : ((3 * 0 * 1 ^ 2 + 2 * 1 * 1 : ℕ) : ZMod 3) ≠ 0 := by
      intro he
      have hdiv := (ZMod.natCast_eq_zero_iff 2 3).mp he
      omega
    obtain ⟨z, -, hz⟩ := lift 0 1 (x.val ^ 3) n 1 h hu k
    exact ⟨x.val, 0, z, by simpa [add_comm] using hz⟩
  · have hderiv : ((3 * 1 * 1 ^ 2 + 2 * 0 * 1 : ℕ) : ZMod p) ≠ 0 := by
      change ((3 : ℕ) : ZMod p) ≠ 0
      intro he
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp he
      exact h3 ((Nat.dvd_prime Nat.prime_three).mp hd |>.resolve_left hp.ne_one)
    obtain ⟨y, z, hyz⟩ : ∃ y z : ZMod p, 2 * y ^ 2 + z ^ 2 = (n : ZMod p) - 1 := by
      by_cases h2 : p = 2
      · subst p
        refine ⟨0, (n : ZMod 2) - 1, ?_⟩
        simp [ZMod.pow_card (p := 2) ((n : ZMod 2) - 1)]
      · exact binary_mod_prime h2 _
    have h : 1 * 1 ^ 3 + 0 * 1 ^ 2 + (2 * y.val ^ 2 + z.val ^ 2) ≡ n [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      simp [hyz]
    obtain ⟨x, -, hx⟩ := lift 1 0 (2 * y.val ^ 2 + z.val ^ 2) n 1 h hderiv k
    exact ⟨x, y.val, z.val, by simpa [add_assoc] using hx⟩

/-- No positive modulus gives a congruence obstruction for A275169. -/
theorem modEq_all (m n : ℕ) (hm : m ≠ 0) :
    ∃ x y z : ℕ, x ^ 3 + 2 * y ^ 2 + z ^ 2 ≡ n [MOD m] := by
  revert hm
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp => exact fun _ => prime_pow hp k n
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨x, y, z, hn⟩ := iha (by omega)
    obtain ⟨x', y', z', hn'⟩ := ihb (by omega)
    let X := Nat.chineseRemainder hab x x'
    let Y := Nat.chineseRemainder hab y y'
    let Z := Nat.chineseRemainder hab z z'
    refine fun _ => ⟨X, Y, Z, (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨?_, ?_⟩⟩
    · exact (((X.prop.1.pow 3).add ((Y.prop.1.pow 2).mul_left 2)).add
        (Z.prop.1.pow 2)).trans hn
    · exact (((X.prop.2.pow 3).add ((Y.prop.2.pow 2).mul_left 2)).add
        (Z.prop.2.pow 2)).trans hn'

/-- Every residue class contains exactly representable numbers above any prescribed bound. -/
theorem arbitrarily_large (m n B : ℕ) (hm : m ≠ 0) :
    ∃ x y z : ℕ, B < x ^ 3 + 2 * y ^ 2 + z ^ 2 ∧ x ^ 3 + 2 * y ^ 2 + z ^ 2 ≡ n [MOD m] := by
  obtain ⟨x, y, z, h⟩ := modEq_all m n hm
  let w := z + m * (B + 1)
  have hBw : B < w := by
    have := Nat.mul_le_mul_right (B + 1) (show 1 ≤ m by omega)
    simp only [one_mul] at this
    dsimp [w]
    omega
  have hw : w ≡ z [MOD m] := by
    simpa only [Nat.add_zero] using
      (Nat.ModEq.refl z).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m (B + 1)))
  exact ⟨x, y, w, hBw.trans_le
    ((Nat.le_self_pow (by decide) w).trans (Nat.le_add_left _ _)),
    ((hw.pow 2).add_left (x ^ 3 + 2 * y ^ 2)).trans h⟩

end A275169

#print axioms A275169.modEq_all
#print axioms A275169.arbitrarily_large
