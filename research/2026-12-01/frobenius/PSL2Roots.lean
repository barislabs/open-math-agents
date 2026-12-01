import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The root count for PSL₂(q) comes from two cyclic torus families and the nonidentity
unipotents. If the unipotents are counted, doubling the formula gives a weighted sum
of the two torus gcds. Otherwise one nontrivial torus gcd already gives enough roots.

AI agents by Baris Ari
-/

namespace FrobeniusPSL2

open scoped MatrixGroups

/-- The order of PSL₂(q), with its central divisor included. -/
def groupOrder (q : ℕ) : ℕ := q * (q * q - 1) / (q - 1).gcd 2

/-- The proposed root count, where p is the characteristic and a and b are the torus orders. -/
def torusRootCount (q p a b n : ℕ) : ℕ :=
  1 + (if p ∣ n then q * q - 1 else 0) +
    q * (q + 1) / 2 * (n.gcd a - 1) + q * (q - 1) / 2 * (n.gcd b - 1)

/-- The published torus count formula, with the split and nonsplit torus orders substituted. -/
def rootCount (q p n : ℕ) : ℕ :=
  let d := (q - 1).gcd 2
  torusRootCount q p ((q - 1) / d) ((q + 1) / d) n

/-- A divisor of k*a*b still divides the product after restricting a and b to its gcds. -/
private theorem dvd_torus_gcds {n k a b : ℕ} (h : n ∣ k * a * b) :
    n ∣ k * n.gcd a * n.gcd b := by
  have hb : n ∣ k * a * n.gcd b := dvd_mul_gcd_of_dvd_mul h
  rw [mul_right_comm] at hb
  have ha : n ∣ k * n.gcd b * n.gcd a := dvd_mul_gcd_of_dvd_mul hb
  rwa [mul_right_comm] at ha

/-- In a nontrivial torus root set the nonidentity contribution pays for twice t*x. -/
private theorem torus_contribution {q t x : ℕ} (hq : 4 ≤ q) (hx : 2 ≤ x) :
    2 * (t * x) ≤ q * t * (x - 1) := by
  have h : 4 * (x - 1) ≤ q * (x - 1) := Nat.mul_le_mul_right _ hq
  calc
    2 * (t * x) = t * (2 * x) := by ring
    _ ≤ t * (q * (x - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = q * t * (x - 1) := by ring

/-- Twice the root count contains the two torus contributions with no division. -/
private theorem twice_torusRootCount {q p a b n : ℕ} (hq : 0 < q) :
    2 * torusRootCount q p a b n =
      2 + 2 * (if p ∣ n then q * q - 1 else 0) +
      q * (q + 1) * (n.gcd a - 1) + q * (q - 1) * (n.gcd b - 1) := by
  have hsucc : 2 ∣ q * (q + 1) := (Nat.even_mul_succ_self q).two_dvd
  have hpred : 2 ∣ q * (q - 1) := by
    simpa [Nat.sub_add_cancel hq, mul_comm] using
      (Nat.even_mul_succ_self (q - 1)).two_dvd
  have half (m k : ℕ) (hm : 2 ∣ m) : 2 * (m / 2 * k) = m * k := by
    rw [← mul_assoc, mul_comm 2, Nat.div_mul_cancel hm]
  rw [torusRootCount, mul_add, mul_add, mul_add, mul_one, half _ _ hsucc, half _ _ hpred]

/-- If the unipotents are counted, the doubled formula is a weighted sum of gcds. -/
private theorem twice_with_unipotents {q p a b n : ℕ} (hq : 0 < q)
    (hp : p ∣ n) (ha : 0 < n.gcd a) (hb : 0 < n.gcd b) :
    2 * torusRootCount q p a b n = q * (q + 1) * n.gcd a + q * (q - 1) * n.gcd b := by
  rw [twice_torusRootCount hq, if_pos hp]
  have hqq : 1 ≤ q * q := Nat.mul_pos hq hq
  nlinarith [Nat.sub_add_cancel hqq, Nat.sub_add_cancel hq, Nat.sub_add_cancel ha,
    Nat.sub_add_cancel hb,
    congrArg (q * (q + 1) * ·) (Nat.sub_add_cancel ha),
    congrArg (q * (q - 1) * ·) (Nat.sub_add_cancel hb),
    congrArg (q * ·) (Nat.sub_add_cancel hq)]

/-- For q ≥ 4, the torus data give strict inequality for every proper divisor above one. -/
private theorem strict_of_torus_parameters {q p f d a b n : ℕ}
    (hq : 4 ≤ q) (hp : p.Prime) (hpow : q = p ^ f)
    (hd : 0 < d) (hd₂ : d ≤ 2) (ha : d * a = q - 1) (hb : d * b = q + 1)
    (hn : 1 < n) (hproper : n < d * q * a * b) (hdvd : n ∣ d * q * a * b) :
    n < torusRootCount q p a b n := by
  let x := n.gcd a
  let y := n.gcd b
  have hq₀ : 0 < q := by omega
  have hx : 0 < x := Nat.gcd_pos_of_pos_left _ (by omega)
  have hy : 0 < y := Nat.gcd_pos_of_pos_left _ (by omega)
  have ha₀ : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at ha; omega)
  have hb₀ : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hb)
  have hxa : x ≤ a := Nat.le_of_dvd ha₀ (Nat.gcd_dvd_right _ _)
  have hyb : y ≤ b := Nat.le_of_dvd hb₀ (Nat.gcd_dvd_right _ _)
  by_cases hpn : p ∣ n
  · have hweighted : 2 * torusRootCount q p a b n = d * q * (b * x + a * y) := by
      rw [twice_with_unipotents hq₀ hpn hx hy, ← ha, ← hb]
      change q * (d * b) * x + q * (d * a) * y = d * q * (b * x + a * y)
      ring
    have hdiv : n ≤ d * q * x * y :=
      Nat.le_of_dvd (by positivity) (dvd_torus_gcds hdvd)
    by_contra! hroots
    have hsum : b * x + a * y ≤ 2 * (x * y) := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hd hq₀)
      rw [← hweighted, show d * q * (2 * (x * y)) = 2 * (d * q * x * y) by ring]
      omega
    have hay : x * y ≤ a * y := Nat.mul_le_mul_right y hxa
    have hbx : x * y ≤ b * x := by
      rw [mul_comm x y]
      exact Nat.mul_le_mul_right x hyb
    have hax : x = a := Nat.eq_of_mul_eq_mul_right hy (by omega)
    have hby : y = b := Nat.eq_of_mul_eq_mul_right hx (by rw [mul_comm y x]; omega)
    rw [hax, hby, show d * q * (b * a + a * b) = 2 * (d * q * a * b) by ring] at hweighted
    omega
  · have hc : n.Coprime q := hpow ▸ (hp.coprime_iff_not_dvd.mpr hpn).symm.pow_right f
    have hdiv : n ∣ d * x * y := by
      have h := dvd_torus_gcds hdvd
      change n ∣ d * q * x * y at h
      exact hc.dvd_of_dvd_mul_left (by simpa only [mul_left_comm, mul_assoc] using h)
    have hle : n ≤ d * x * y := Nat.le_of_dvd (by positivity) hdiv
    have hcount := twice_torusRootCount (p := p) (a := a) (b := b) (n := n) hq₀
    rw [if_neg hpn] at hcount
    change 2 * torusRootCount q p a b n =
      2 + 2 * 0 + q * (q + 1) * (x - 1) + q * (q - 1) * (y - 1) at hcount
    by_cases hx₂ : 2 ≤ x
    · have hbound : d * x * y ≤ (q + 1) * x := by
        calc
          d * x * y = d * y * x := by ring
          _ ≤ d * b * x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hyb)
          _ = (q + 1) * x := by rw [hb]
      have hterm := torus_contribution (t := q + 1) hq hx₂
      omega
    · by_cases hy₂ : 2 ≤ y
      · have hbound : d * x * y ≤ (q - 1) * y := by
          rw [← ha]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hxa)
        have hterm := torus_contribution (t := q - 1) hq hy₂
        omega
      · have hx₁ : x = 1 := by omega
        have hy₁ : y = 1 := by omega
        have hsmall : n ≤ d := by simpa [hx₁, hy₁] using hle
        have hn₂ : n = 2 := by omega
        have hd₂' : d = 2 := by omega
        rw [hd₂'] at ha hb
        have hab : b = a + 1 := by omega
        have hodd : ¬ 2 ∣ a := by
          intro h
          have : n.gcd a = 2 := by rw [hn₂, Nat.gcd_eq_left h]
          omega
        have heven : 2 ∣ b := by
          rw [Nat.dvd_iff_mod_eq_zero] at hodd ⊢
          omega
        have : n.gcd b = 2 := by rw [hn₂, Nat.gcd_eq_left heven]
        omega

/-- For a prime power q ≥ 4, the published count exceeds every proper divisor above one. -/
theorem strict_rootCount {q p f n : ℕ} (hq : 4 ≤ q) (hp : p.Prime) (hpow : q = p ^ f)
    (hn : 1 < n) (hproper : n < groupOrder q) (hdvd : n ∣ groupOrder q) :
    n < rootCount q p n := by
  let d := (q - 1).gcd 2
  let a := (q - 1) / d
  let b := (q + 1) / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (by decide)
  have hd₂ : d ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  have hda : d ∣ q - 1 := Nat.gcd_dvd_left _ _
  have hdb : d ∣ q + 1 := by
    have h := Nat.dvd_add hda (Nat.gcd_dvd_right (q - 1) 2)
    rwa [show q - 1 + 2 = q + 1 by omega] at h
  have ha : d * a = q - 1 := Nat.mul_div_cancel' hda
  have hb : d * b = q + 1 := Nat.mul_div_cancel' hdb
  have horder : groupOrder q = d * q * a * b := by
    have hqq : q * q - 1 = (q - 1) * (q + 1) := by
      simpa only [pow_two, Nat.one_mul, Nat.mul_comm] using Nat.pow_two_sub_pow_two q 1
    unfold groupOrder
    change q * (q * q - 1) / d = d * q * a * b
    rw [hqq, ← ha, ← hb]
    rw [show q * (d * a * (d * b)) = d * q * a * b * d by ring]
    exact Nat.mul_div_cancel _ hd
  rw [horder] at hproper hdvd
  exact strict_of_torus_parameters hq hp hpow hd hd₂ ha hb hn hproper hdvd

/-- The finite-group conclusion from the order and the root count at n. -/
theorem strict_root_count_of_formula {G : Type*} [Group G] {q p f n : ℕ}
    (hq : 4 ≤ q) (hp : p.Prime) (hpow : q = p ^ f) (horder : Nat.card G = groupOrder q)
    (hroots : {x : G | x ^ n = 1}.ncard = rootCount q p n)
    (hn : 1 < n) (hproper : n < Nat.card G) (hdvd : n ∣ Nat.card G) :
    n < {x : G | x ^ n = 1}.ncard := by
  rw [horder] at hproper hdvd
  rw [hroots]
  exact strict_rootCount hq hp hpow hn hproper hdvd

/-- The rank-two matrix group satisfies the strict bound given its two counting formulas. -/
theorem strict_PSL2_root_count (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hq : 4 ≤ Fintype.card F) (horder : Nat.card PSL(2, F) = groupOrder (Fintype.card F))
    (hroots : {x : PSL(2, F) | x ^ n = 1}.ncard = rootCount (Fintype.card F) (ringChar F) n)
    (hn : 1 < n) (hproper : n < Nat.card PSL(2, F)) (hdvd : n ∣ Nat.card PSL(2, F)) :
    n < {x : PSL(2, F) | x ^ n = 1}.ncard := by
  obtain ⟨f, hp, hpow⟩ := FiniteField.card F (ringChar F)
  exact strict_root_count_of_formula hq hp hpow horder hroots hn hproper hdvd

end FrobeniusPSL2

#print axioms FrobeniusPSL2.strict_rootCount
#print axioms FrobeniusPSL2.strict_root_count_of_formula
#print axioms FrobeniusPSL2.strict_PSL2_root_count
