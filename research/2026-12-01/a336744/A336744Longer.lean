import A336744Extension
import Mathlib.NumberTheory.SumTwoSquares

/-!
Credit: AI agents by Baris Ari (@barislabs)

If b and b-1 are not sums of two squares, and b² and b²-1 have no
representations using two digits, the complement of {0, 1, b, b²}
inside [0, 2b²) is forward invariant. A finite orbit there gives a
periodic point. The bases 124 * 2^(15600*t) satisfy these conditions.
-/

namespace OMA.A336744Longer

open OMA.S_oeis_a336744

/-- Separate the last digit, including for the input zero. -/
private theorem ssq_step {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    Ssq b n = (n % b) ^ 2 + Ssq b (n / b) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp [Ssq, Nat.digits_of_two_le_of_pos hb hn]

/-- The digit-square sum of a one-digit input is its square. -/
private theorem ssq_single {b n : ℕ} (hn : n < b) : Ssq b n = n ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn₀
  · simp [Ssq]
  · simp [Ssq, Nat.digits_of_lt b n hn₀.ne' hn]

/-- Range in which none of the exceptional states is allowed. -/
private def Safe (b n : ℕ) : Prop := 1 < n ∧ n < 2 * b ^ 2 ∧ n ≠ b ∧ n ≠ b ^ 2

/-- The hypotheses exclude every predecessor of 0, 1, b and b² from the safe range. -/
private theorem safe_step {b n : ℕ} (hb : 2 < b)
    (hsmall : ∀ x y : ℕ, x < b → y < b → x ^ 2 + y ^ 2 ≠ b)
    (hsmall' : ∀ x y : ℕ, x < b → y < b → x ^ 2 + y ^ 2 + 1 ≠ b)
    (hlarge : ∀ x y : ℕ, x < b → y < b → x ^ 2 + y ^ 2 ≠ b ^ 2)
    (hlarge' : ∀ x y : ℕ, x < b → y < b → x ^ 2 + y ^ 2 + 1 ≠ b ^ 2)
    (hn : Safe b n) : Safe b (Ssq b n) := by
  obtain ⟨hn₁, hn₂, hnb, hnb₂⟩ := hn
  let x := n % b
  let y := (n / b) % b
  let c := (n / b) / b
  have hx : x < b := Nat.mod_lt _ (by omega)
  have hy : y < b := Nat.mod_lt _ (by omega)
  have hc : c < 2 := by
    dsimp [c]
    rw [Nat.div_div_eq_div_mul]
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    simpa only [pow_two, Nat.mul_comm 2] using hn₂
  have hnrep : n = x + b * (y + b * c) := by
    dsimp [x, y, c]
    rw [Nat.mod_add_div, Nat.mod_add_div]
  have hs : Ssq b n = x ^ 2 + y ^ 2 + c ^ 2 := by
    rw [ssq_step (by omega) n, ssq_step (by omega) (n / b), ← add_assoc]
    exact congrArg (x ^ 2 + y ^ 2 + ·) (ssq_single (show c < b by omega))
  have hbound : x ^ 2 + y ^ 2 + c ^ 2 < 2 * b ^ 2 := by
    have hx' : x ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
    have hy' : y ^ 2 ≤ (b - 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
    have hc' : c ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega : c ≤ 1) 2
    have hb' : b - 1 + 1 = b := by omega
    nlinarith
  rw [hs]
  refine ⟨?_, hbound, ?_, ?_⟩
  · by_contra! h
    have hx' : x ≤ 1 := by nlinarith
    have hy' : y ≤ 1 := by nlinarith
    interval_cases x <;> interval_cases y <;> interval_cases c <;> simp_all [pow_two]
  · interval_cases c
    · simpa using hsmall x y hx hy
    · simpa using hsmall' x y hx hy
  · interval_cases c
    · simpa using hlarge x y hx hy
    · simpa using hlarge' x y hx hy

/-- Isolating the backwards orbit of 1 supplies a finite orbit disjoint from it. -/
theorem periodic_of_square_obstructions {b : ℕ} (hb : 2 < b)
    (hsmall : ∀ x y : ℕ, x < b → y < b → x ^ 2 + y ^ 2 ≠ b)
    (hsmall' : ∀ x y : ℕ, x < b → y < b → x ^ 2 + y ^ 2 + 1 ≠ b)
    (hlarge : ∀ x y : ℕ, x < b → y < b → x ^ 2 + y ^ 2 ≠ b ^ 2)
    (hlarge' : ∀ x y : ℕ, x < b → y < b → x ^ 2 + y ^ 2 + 1 ≠ b ^ 2) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  let orbit (k : ℕ) := (Ssq b)^[k] 2
  have safe (k : ℕ) : Safe b (orbit k) := by
    induction k with
    | zero =>
      have hb₂ : 2 < b ^ 2 := by nlinarith
      change Safe b 2
      exact ⟨by decide, by omega, by omega, by omega⟩
    | succ k ih =>
      change Safe b ((Ssq b)^[k + 1] 2)
      rw [Function.iterate_succ_apply']
      exact safe_step hb hsmall hsmall' hlarge hlarge' ih
  let bounded (k : ℕ) : Fin (2 * b ^ 2) := ⟨orbit k, (safe k).2.1⟩
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite bounded
  have collision : orbit i = orbit j := congrArg Fin.val h
  suffices aux : ∀ i j, i < j → orbit i = orbit j → ∃ m : ℕ, m ≠ 1 ∧ PerPt b m by
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact aux i j hij collision
    · exact aux j i hij collision.symm
  intro i j hij h
  refine ⟨orbit i, (safe i).1.ne', (safe i).1.le, j - i, by omega, ?_⟩
  change (Ssq b)^[j - i] ((Ssq b)^[i] 2) = orbit i
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  exact h.symm

/-- Squares of residues suffice to test any congruence about two squares. -/
private theorem mod_sq_add_sq (m x y : ℕ) :
    (x ^ 2 + y ^ 2) % m = ((x % m) ^ 2 + (y % m) ^ 2) % m :=
  (((Nat.mod_modEq x m).pow 2).add ((Nat.mod_modEq y m).pow 2)).symm

/-- If the sum of two squares is a multiple of four, both roots are even. -/
private theorem even_roots {x y : ℕ} (h : (x ^ 2 + y ^ 2) % 4 = 0) :
    2 ∣ x ∧ 2 ∣ y := by
  have table : ∀ a d : Fin 4, (a.val ^ 2 + d.val ^ 2) % 4 = 0 →
      2 ∣ a.val ∧ 2 ∣ d.val := by decide
  rw [mod_sq_add_sq] at h
  obtain ⟨hx, hy⟩ := table ⟨x % 4, Nat.mod_lt _ (by decide)⟩
    ⟨y % 4, Nat.mod_lt _ (by decide)⟩ h
  exact ⟨(Nat.dvd_mod_iff (show 2 ∣ 4 by decide)).mp hx,
    (Nat.dvd_mod_iff (show 2 ∣ 4 by decide)).mp hy⟩

/-- The only zero of the sum of two squares modulo 31 is the zero pair. -/
private theorem roots_31 {x y : ℕ} (h : 31 ∣ x ^ 2 + y ^ 2) :
    31 ∣ x ∧ 31 ∣ y := by
  have table : ∀ a d : Fin 31, (a.val ^ 2 + d.val ^ 2) % 31 = 0 →
      a.val = 0 ∧ d.val = 0 := by decide +kernel
  rw [Nat.dvd_iff_mod_eq_zero, mod_sq_add_sq] at h
  obtain ⟨hx, hy⟩ := table ⟨x % 31, Nat.mod_lt _ (by decide)⟩
    ⟨y % 31, Nat.mod_lt _ (by decide)⟩ h
  exact ⟨Nat.dvd_of_mod_eq_zero hx, Nat.dvd_of_mod_eq_zero hy⟩

/-- A multiple of 31 that is not a multiple of 31² cannot be a sum of two squares. -/
private theorem digit_sum_ne_31_mul_two_pow (k x y : ℕ) :
    x ^ 2 + y ^ 2 ≠ 31 * 2 ^ k := by
  intro h
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := roots_31 (h ▸ dvd_mul_right 31 (2 ^ k))
  rw [hu, hv] at h
  have h' : 2 ^ k = 31 * (u ^ 2 + v ^ 2) := by nlinarith
  exact (show ¬31 ∣ (2 : ℕ) by decide)
    ((show Nat.Prime 31 by decide).dvd_of_dvd_pow ⟨_, h'⟩)

/-- Stripping powers of two leaves only the trivial representation of 31². -/
private theorem only_trivial_squares (k : ℕ) {x y : ℕ}
    (h : x ^ 2 + y ^ 2 = (31 * 2 ^ k) ^ 2) : x = 0 ∨ y = 0 := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, mul_one] at h
    have hd : 31 ∣ x ^ 2 + y ^ 2 := by rw [h, pow_two]; exact dvd_mul_right _ _
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := roots_31 hd
    rw [hu, hv] at h ⊢
    have huv : u ^ 2 + v ^ 2 = 1 := by nlinarith
    have hu' : u ≤ 1 := by nlinarith
    have hv' : v ≤ 1 := by nlinarith
    interval_cases u <;> interval_cases v <;> simp_all
  | succ k ih =>
    have h' : x ^ 2 + y ^ 2 = 4 * (31 * 2 ^ k) ^ 2 := by rw [h, pow_succ]; ring
    have hd : (x ^ 2 + y ^ 2) % 4 = 0 := by rw [h']; exact Nat.mul_mod_right _ _
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := even_roots hd
    rw [hu, hv] at h' ⊢
    simpa using ih (show u ^ 2 + v ^ 2 = (31 * 2 ^ k) ^ 2 by nlinarith)

/-- Residues 3 and 6 modulo nine cannot occur as sums of two squares. -/
private theorem not_three_or_six {x y : ℕ} :
    (x ^ 2 + y ^ 2) % 9 ≠ 3 ∧ (x ^ 2 + y ^ 2) % 9 ≠ 6 := by
  have table : ∀ a d : Fin 9, (a.val ^ 2 + d.val ^ 2) % 9 ≠ 3 ∧
      (a.val ^ 2 + d.val ^ 2) % 9 ≠ 6 := by decide
  rw [mod_sq_add_sq]
  exact table ⟨x % 9, Nat.mod_lt _ (by decide)⟩ ⟨y % 9, Nat.mod_lt _ (by decide)⟩

/-- A base of the form 31*2^k congruent to 7 modulo nine meets the invariant criterion. -/
theorem periodic_of_31_mul_two_pow (k : ℕ) (hmod : (31 * 2 ^ k) % 9 = 7) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt (31 * 2 ^ k) m := by
  let b := 31 * 2 ^ k
  change b % 9 = 7 at hmod
  have hb : 2 < b := by
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    dsimp [b]
    omega
  have hb₂ : b ^ 2 % 9 = 4 := by rw [Nat.pow_mod, hmod]
  apply periodic_of_square_obstructions hb
  · exact fun x y _ _ => digit_sum_ne_31_mul_two_pow k x y
  · intro x y _ _ h
    have h' := congrArg (· % 9) h
    rw [Nat.add_mod, hmod] at h'
    exact (not_three_or_six (x := x) (y := y)).2 (by omega)
  · intro x y hx hy h
    rcases only_trivial_squares k h with rfl | rfl <;> nlinarith
  · intro x y _ _ h
    have h' := congrArg (· % 9) h
    rw [Nat.add_mod, hb₂] at h'
    exact (not_three_or_six (x := x) (y := y)).1 (by omega)

/-- An unbounded family of even bases outside the eight previously handled progressions. -/
def base (t : ℕ) : ℕ := 31 * 2 ^ (2 + 15600 * t)

/-- One common period for the six moduli used by the family. -/
private theorem base_modEq (t m d : ℕ) (hd : d ∣ 15600) (h : 2 ^ d ≡ 1 [MOD m]) :
    base t ≡ 124 [MOD m] := by
  obtain ⟨k, hk⟩ := hd
  have h' := h.pow (k * t)
  rw [← pow_mul, one_pow] at h'
  have he : d * (k * t) = 15600 * t := by rw [hk, mul_assoc]
  rw [he] at h'
  unfold base
  rw [pow_add, ← mul_assoc]
  simpa using h'.mul_left 124

/-- Every member has a periodic point outside the basin of 1. -/
theorem family_periodic (t : ℕ) : ∃ m : ℕ, m ≠ 1 ∧ PerPt (base t) m := by
  exact periodic_of_31_mul_two_pow _ (base_modEq t 9 6 (by decide) (by decide))

/-- No member was covered by the eight affine two-digit progressions. -/
theorem family_outside (t : ℕ) :
    let b := base t
    100 < b ∧ Even b ∧ b ≠ 120 ∧ ¬ A336744Prime.HasCycleResidue b ∧ b % 125 ≠ 85 := by
  have hb : 124 ≤ base t := by
    unfold base
    rw [pow_add, ← mul_assoc]
    have h : 0 < (2 : ℕ) ^ (15600 * t) := by positivity
    omega
  have he : Even (base t) := by
    unfold base
    rw [pow_add]
    exact ⟨62 * 2 ^ (15600 * t), by ring⟩
  refine ⟨by omega, he, by omega, ?_, ?_⟩
  · unfold A336744Prime.HasCycleResidue
    rw [base_modEq t 17 8 (by decide) (by decide),
      base_modEq t 53 52 (by decide) (by decide),
      base_modEq t 65 12 (by decide) (by decide),
      base_modEq t 101 100 (by decide) (by decide)]
    decide
  · rw [base_modEq t 125 100 (by decide) (by decide)]
    decide

/-- The base family is unbounded. -/
theorem family_unbounded : ∀ n : ℕ, ∃ t, n < base t := by
  intro n
  refine ⟨n, ?_⟩
  have h : n < (2 : ℕ) ^ n := Nat.lt_two_pow_self
  have hp : (2 : ℕ) ^ n ≤ 2 ^ (2 + 15600 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold base
  omega

/-- Base 124 is an uncovered prime case and its displayed orbit has least period four. -/
theorem prime_four_cycle :
    (124 ^ 2 + 1 : ℕ).Prime ∧
      (Ssq 124)^[4] 6805 = 6805 ∧
      ∀ k : ℕ, 0 < k → k < 4 → (Ssq 124)^[k] 6805 ≠ 6805 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · norm_num [Nat.iterate, ssq_step, ssq_single, Ssq]
  · intro k hk hk₄
    interval_cases k <;> norm_num [Nat.iterate, ssq_step, ssq_single, Ssq] at *

/-- The four square obstructions can be removed from the exact remaining branch. -/
def HasSquareObstructions (b : ℕ) : Prop :=
  ∀ x y : ℕ, x < b → y < b →
    x ^ 2 + y ^ 2 ≠ b ∧ x ^ 2 + y ^ 2 + 1 ≠ b ∧
      x ^ 2 + y ^ 2 ≠ b ^ 2 ∧ x ^ 2 + y ^ 2 + 1 ≠ b ^ 2

/-- The remaining prime cases after using the square obstructions. -/
def Remaining : Prop :=
  ∀ b : ℕ, 100 < b → Even b → (b ^ 2 + 1).Prime → ¬ A336744Prime.HasCycleResidue b →
    b % 125 ≠ 85 → b ≠ 120 → ¬ HasSquareObstructions b → ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- Removing the bases handled by the invariant criterion preserves exact equivalence. -/
theorem prime_branch_iff : OMA.R_oeis_a336744_R1_H2_R1.H2 ↔ Remaining := by
  rw [A336744TwoDigit.prime_branch_iff]
  constructor
  · intro prev b hb he hp hold hnew h120 _
    exact prev b hb he hp hold hnew h120
  · intro rem b hb he hp hold hnew h120
    by_cases h : HasSquareObstructions b
    · exact periodic_of_square_obstructions (by omega)
        (fun x y hx hy => (h x y hx hy).1)
        (fun x y hx hy => (h x y hx hy).2.1)
        (fun x y hx hy => (h x y hx hy).2.2.1)
        (fun x y hx hy => (h x y hx hy).2.2.2)
    · exact rem b hb he hp hold hnew h120 h

end OMA.A336744Longer

#print axioms OMA.A336744Longer.periodic_of_square_obstructions


#print axioms OMA.A336744Longer.periodic_of_31_mul_two_pow
#print axioms OMA.A336744Longer.family_periodic
#print axioms OMA.A336744Longer.family_outside
#print axioms OMA.A336744Longer.family_unbounded
#print axioms OMA.A336744Longer.prime_four_cycle
#print axioms OMA.A336744Longer.prime_branch_iff
