import SomosOdd
import Mathlib.Tactic.IntervalCases

/-!
# The first odd Somos numerator at powers of two

AI agents by Baris Ari

Modulo sixteen, four steps eliminate the ordinary window. The remaining
weighted window, indexed backwards, obeys a recurrence on doubled indices.
Away from powers of two it stays at minus one. On powers of two it alternates
between one and thirteen. The first numerator is eight modulo sixteen for
even exponents and twelve for odd exponents, so the quotient at 2k is nonintegral.
-/

namespace SomosPowerTwo
open Finset SomosOdd OMA.S_oeis_a101591

private abbrev R := ZMod 16

variable {m : ℕ} {F : ℕ → R}

private abbrev U (m : ℕ) (F : ℕ → R) (s : ℕ) := window m F (m+s)

/-- Powers of two from the fourth onwards vanish modulo sixteen. -/
private theorem pow_zero_of_four_le (n : ℕ) (hn : 4 ≤ n) : (2 : R)^n = 0 := by
  rw [show n = 4+(n-4) by omega, pow_add, show (2:R)^4 = 0 by decide, zero_mul]

/-- Only the first four terms have nonzero weights. -/
private theorem weighted_four (s : ℕ) (hs : 4 ≤ s) :
    weighted m F s = block m F (2*s-1) + 2*block m F (2*s-2) +
      4*block m F (2*s-3) + 8*block m F (2*s-4) := by
  rw [weighted, show range s = range (4+(s-4)) by congr 1; omega, sum_range_add]
  have rest : (∑ j ∈ range (s-4), (2:R)^(4+j)*block m F (2*s-1-(4+j))) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [pow_zero_of_four_le _ (by omega), zero_mul]
  rw [rest, add_zero]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, Nat.sub_zero]
  rw [show 2*s-1-1=2*s-2 by omega, show 2*s-1-2=2*s-3 by omega,
    show 2*s-1-3=2*s-4 by omega]
  congr 1

variable (D : Prefix m F) (hm0 : (m:R) = 0)
include D hm0

/-- The early geometric formula reduced modulo sixteen. -/
private theorem early_residue (t : ℕ) (ht : t ≤ m) :
    block m F t = 1-2^t := by
  rw [early D _ ht, hm0]
  ring

/-- From the fourth position onwards the early block is constant modulo sixteen. -/
private theorem early_one (t : ℕ) (ht : 4 ≤ t) (hb : t ≤ m) : block m F t = 1 := by
  rw [early_residue D hm0 t hb, pow_zero_of_four_le t ht, sub_zero]

/-- The late block is the difference between the two windows. -/
private theorem late_residue (s : ℕ) (hs : s ≤ m) : block m F (m+s) = U m F s-weighted m F s := by
  rw [late D s hs, hm0]
  ring

/-- One step of the ordinary window after eliminating its incoming term. -/
private theorem ordinary_step (s : ℕ) (hs : s ≤ m) :
    U m F (s+1) = 2*U m F s - weighted m F s - block m F s := by
  have h := window_update m F (m+s) (by have := D.size; omega)
  rw [show m+s+1=m+(s+1) by omega, show 2*m+1+(m+s)-m=2*m+1+s by omega] at h
  change U m F (s+1) + block m F s = U m F s + block m F (m+s) at h
  rw [late_residue D hm0 s hs] at h
  linear_combination h

/-- Four ordinary steps erase the old window and the early perturbations. -/
private theorem late_four (s : ℕ) (hs : s+4 ≤ m) :
    block m F (m+(s+4)) = 1-weighted m F (s+4)-weighted m F (s+3)-2*weighted m F (s+2) -
      4*weighted m F (s+1)-8*weighted m F s := by
  have h0 := ordinary_step D hm0 s (by omega)
  have h1 := ordinary_step D hm0 (s+1) (by omega)
  have h2 := ordinary_step D hm0 (s+2) (by omega)
  have h3 := ordinary_step D hm0 (s+3) (by omega)
  rw [early_residue D hm0 s (by omega)] at h0
  rw [early_residue D hm0 (s+1) (by omega)] at h1
  rw [early_residue D hm0 (s+2) (by omega)] at h2
  rw [early_residue D hm0 (s+3) (by omega)] at h3
  rw [late_residue D hm0 (s+4) hs]
  have h16 : (16 : R) = 0 := by decide
  simp only [pow_add, pow_one] at h1 h2 h3
  rw [show (2:R)^2=4 by decide] at h2
  rw [show (2:R)^3=8 by decide] at h3
  linear_combination h3 + 2*h2 + 4*h1 + 8*h0 +
    h16 * (U m F s + 2*2^s - 1)

/-- A weighted window entirely in the constant part of the early block. -/
private theorem early_weights (s : ℕ) (hs : 4 ≤ s) (hb : s ≤ m/2) :
    weighted m F s = -1 := by
  rw [weighted_four _ hs]
  have b (i : ℕ) (hi : i ≤ 4) : block m F (2*s-i) = 1 :=
    early_one D hm0 _ (by omega) (by omega)
  rw [b 1 (by omega), b 2 (by omega), b 3 (by omega), b 4 (by omega)]
  decide

private def baseBlock (s : ℕ) : R :=
  match s with
  | 1 => 3
  | 2 => 3
  | 3 => 5
  | 4 => 9
  | _ => 1

omit D hm0 in
/-- The finite list of splice exceptions ends at the fourth position. -/
private theorem baseBlock_one {s : ℕ} (hs : 5 ≤ s) : baseBlock s = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t+5 := ⟨s-5, by omega⟩
  rfl

/-- The splice from the early block has only four exceptional entries. -/
private theorem initial_late_block (hm : 16 ≤ m) (s : ℕ) (hs : s ≤ m/2) :
    block m F (m+s) = baseBlock s := by
  by_cases hsmall : s ≤ 7
  · -- Through the splice, both windows can be computed from the geometric early block.
    let w (i : ℕ) := ∑ j ∈ range i, (2 : R)^j * (1-2^(2*i-1-j))
    let u : ℕ → R := Nat.rec 1 fun i prev => 2*prev-w i-(1-2^i)
    have hw (i : ℕ) (hi : i ≤ m/2) : weighted m F i = w i := by
      apply sum_congr rfl
      intro j hj
      rw [early_residue D hm0 _ (by omega)]
    have hu (i : ℕ) (hi : i ≤ m/2) : U m F i = u i := by
      induction i with
      | zero =>
        have h := late_residue D hm0 0 (by omega)
        rw [show weighted m F 0 = 0 by simp [weighted], sub_zero,
          Nat.add_zero, early_one D hm0 m (by omega) le_rfl] at h
        exact h.symm
      | succ i ih =>
        rw [ordinary_step D hm0 i (by omega), ih (by omega), hw i (by omega),
          early_residue D hm0 i (by omega)]
    rw [late_residue D hm0 s (by omega), hu s hs, hw s hs]
    interval_cases s <;> decide
  · -- After the splice, the four-step formula uses only constant early weights.
    let t := s-4
    have e : s = t+4 := by dsimp [t]; omega
    rw [baseBlock_one (by omega), e, late_four D hm0 t (by omega),
      early_weights D hm0 (t+4) (by omega) (by omega),
      early_weights D hm0 (t+3) (by omega) (by omega),
      early_weights D hm0 (t+2) (by omega) (by omega),
      early_weights D hm0 (t+1) (by omega) (by omega),
      early_weights D hm0 t (by omega) (by omega)]
    decide

private abbrev V (m : ℕ) (F : ℕ → R) (j : ℕ) := weighted m F (m+1-j)

/-- Backwards indexing turns the weighted update into a doubling recurrence. -/
private theorem backward_step (hm : 16 ≤ m) (j : ℕ) (hj : 1 ≤ j ∧ 4*j ≤ m) :
    V m F j = -1-V m F (2*j)-3*V m F (2*j+1) -
      8*V m F (2*j+2)-4*V m F (2*j+3) := by
  let a := m-2*j-6
  have bound : a+7 ≤ m := by dsimp [a]; omega
  unfold V
  rw [weighted_four _ (by omega),
    show 2*(m+1-j)-1=m+(a+3+4) by dsimp [a]; omega,
    show 2*(m+1-j)-2=m+(a+2+4) by dsimp [a]; omega,
    show 2*(m+1-j)-3=m+(a+1+4) by dsimp [a]; omega,
    show 2*(m+1-j)-4=m+(a+4) by dsimp [a]; omega,
    late_four D hm0 (a+3) (by omega), late_four D hm0 (a+2) (by omega),
    late_four D hm0 (a+1) (by omega), late_four D hm0 a (by omega),
    show m+1-2*j=a+7 by dsimp [a]; omega,
    show m+1-(2*j+1)=a+6 by dsimp [a]; omega,
    show m+1-(2*j+2)=a+5 by dsimp [a]; omega,
    show m+1-(2*j+3)=a+4 by dsimp [a]; omega]
  simp only [Nat.add_assoc]
  have h16 : (16 : R) = 0 := by decide
  linear_combination h16 * (1 - weighted m F (a+4) - 2*weighted m F (a+3) -
    3*weighted m F (a+2) - 4*weighted m F (a+1) - 4*weighted m F a)

/-- At the top of the backwards range, only the midpoint is exceptional. -/
private theorem backward_base {M : ℕ} (hm : m = 4*M) (hM : 4 ≤ M)
    (j : ℕ) (hj : M < j ∧ j ≤ 2*M+3) :
    V m F j = if j = 2*M then 1 else -1 := by
  have hm16 : 16 ≤ m := by omega
  by_cases h : j = 2*M
  · rw [if_pos h]
    have e : m+1-j=2*M+1 := by omega
    change weighted m F (m+1-j) = _
    rw [e, weighted_four _ (by omega),
      show 2*(2*M+1)-1=m+1 by omega,
      show 2*(2*M+1)-2=m by omega,
      show 2*(2*M+1)-3=m-1 by omega,
      show 2*(2*M+1)-4=m-2 by omega,
      initial_late_block D hm0 hm16 1 (by omega)]
    rw [early_one D hm0 m (by omega) le_rfl,
      early_one D hm0 (m-1) (by omega) (by omega),
      early_one D hm0 (m-2) (by omega) (by omega)]
    decide
  rw [if_neg h]
  by_cases h' : 2*M < j
  · exact early_weights D hm0 _ (by omega) (by omega)
  let d := 2*M-j
  have hd : 1 ≤ d ∧ d < M := by dsimp [d]; omega
  change weighted m F (m+1-j) = _
  rw [weighted_four _ (by omega),
    show 2*(m+1-j)-1=m+(2*d+1) by dsimp [d]; omega,
    show 2*(m+1-j)-2=m+2*d by dsimp [d]; omega,
    show 2*(m+1-j)-3=m+(2*d-1) by dsimp [d]; omega,
    show 2*(m+1-j)-4=m+(2*d-2) by dsimp [d]; omega]
  rw [initial_late_block D hm0 hm16 (2*d+1) (by omega),
    initial_late_block D hm0 hm16 (2*d) (by omega),
    initial_late_block D hm0 hm16 (2*d-1) (by omega),
    initial_late_block D hm0 hm16 (2*d-2) (by omega)]
  by_cases hsmall : d ≤ 3
  · have hdpos : 1 ≤ d := hd.1
    interval_cases d <;> decide
  · rw [baseBlock_one (s := 2*d+1) (by omega), baseBlock_one (s := 2*d) (by omega),
      baseBlock_one (s := 2*d-1) (by omega), baseBlock_one (s := 2*d-2) (by omega)]
    decide

omit D hm0 in
/-- Doubling reflects whether an index is a power of two. -/
private theorem double_power {j a : ℕ} (h : 2*j = 2^a) :
    ∃ b : ℕ, j = 2^b := by
  cases a with
  | zero => simp at h
  | succ a =>
    rw [pow_succ, mul_comm (2^a)] at h
    exact ⟨a, by omega⟩

omit D hm0 in
/-- An odd index greater than one is never a power of two. -/
private theorem odd_not_power (j i a : ℕ) (hj : 1 ≤ j) :
    2*j+2*i+1 ≠ 2^a := by
  cases a with
  | zero => simp; omega
  | succ a => rw [pow_succ]; omega

/-- All weights are odd, and indices off the powers of two have residue minus one. -/
private theorem backward_class {M : ℕ} (hm : m = 4*2^M) (hM : 2 ≤ M)
    (j : ℕ) (hj : 1 ≤ j) (hb : j ≤ 2*2^M+3) :
    8*V m F j = 8 ∧ ((∀ a : ℕ, j ≠ 2^a) → V m F j = -1) := by
  have hsize : 4 ≤ 2^M := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hM)
  have hm16 : 16 ≤ m := by omega
  generalize he : 2*2^M+3-j = n
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases htop : 2^M < j
    · rw [backward_base D hm0 hm hsize j ⟨htop, hb⟩]
      by_cases heq : j = 2*2^M
      · rw [if_pos heq]
        refine ⟨by decide, fun hn => (hn (M+1) ?_).elim⟩
        rw [heq, pow_succ, mul_comm]
      · rw [if_neg heq]
        exact ⟨by decide, fun _ => rfl⟩
    have h4 : 4*j ≤ m := by omega
    have hnext (a : ℕ) (ha : a ≤ 3) :=
      ih (2*2^M+3-(2*j+a)) (by omega) (2*j+a) (by omega) (by omega) rfl
    have h0 := hnext 0 (by decide)
    have h1 := (hnext 1 (by decide)).2 (fun a => by simpa using odd_not_power j 0 a hj)
    have h2 := (hnext 2 (by decide)).1
    have h3 := (hnext 3 (by decide)).2 (fun a => by simpa using odd_not_power j 1 a hj)
    simp only [Nat.add_zero] at h0
    rw [backward_step D hm0 hm16 j ⟨hj, h4⟩, h1, h2, h3]
    constructor
    · have h16 : (16:R) = 0 := by decide
      linear_combination -h0.1 + h16 * (-2)
    · intro hp
      rw [h0.2 (fun a h => (double_power h).elim fun b hb => hp b hb)]
      decide

/-- On the powers of two the weighted residues alternate from the top endpoint. -/
private theorem backward_power {M : ℕ} (hm : m = 4*2^M) (hM : 2 ≤ M) (d : ℕ) :
    ∀ a : ℕ, a+d=M+1 → V m F (2^a) = if d%2=0 then 1 else 13 := by
  have hsize : 4 ≤ 2^M := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hM)
  have hm16 : 16 ≤ m := by omega
  induction d with
  | zero =>
    intro a ha
    have e : 2^a=2*2^M := by rw [show a=M+1 by omega, pow_succ, mul_comm]
    rw [backward_base D hm0 hm hsize _ (by omega), if_pos e]
    rfl
  | succ d ih =>
    intro a ha
    have hp : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
    have hle : 2^a ≤ 2^M := Nat.pow_le_pow_right (by decide) (by omega)
    have hnext (i : ℕ) (hi : i ≤ 3) :=
      backward_class D hm0 hm hM (2*2^a+i) (by omega) (by omega)
    have h1 := (hnext 1 (by decide)).2 (fun b => by simpa using odd_not_power (2^a) 0 b hp)
    have h2 := (hnext 2 (by decide)).1
    have h3 := (hnext 3 (by decide)).2 (fun b => by simpa using odd_not_power (2^a) 1 b hp)
    rw [backward_step D hm0 hm16 _ ⟨hp, by omega⟩, h1, h2, h3,
      show 2*2^a=2^(a+1) by rw [pow_succ, mul_comm], ih (a+1) (by omega)]
    by_cases h : d%2=0
    · rw [if_pos h, if_neg (by omega)]
      decide
    · rw [if_neg h, if_pos (by omega)]
      decide

omit D hm0

/-- Reduction modulo sixteen preserves the prefix equations. -/
private theorem source_mod (m : ℕ) (hm : 4 ≤ m) :
    Prefix m (fun i => ((sourcePrefix m i : ℤ) : R)) := by
  have D := source_data m hm
  refine ⟨hm, fun i hi => by rw [D.init i hi]; rfl, ?_⟩
  intro t ht
  change ((block m (sourcePrefix m) t : ℤ) : R) = _
  rw [D.step t ht]
  push_cast
  rfl

/-- The exact first numerator for half-order 2^r has a small residue modulo sixteen. -/
theorem first_numerator_residue (r : ℕ) (hr : 4 ≤ r) :
    let m := 2^r
    ((numOne m (sourcePrefix m) : ℤ) : ZMod 16) = if r%2=0 then 8 else 12 := by
  let M := r-2
  let m := 2^r
  have hm : m = 4*2^M := calc
    m = 2^(2+M) := congrArg (fun i : ℕ => 2^i) (by dsimp [M]; omega)
    _ = 4*2^M := by rw [pow_add]; rfl
  have hm16 : 16 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hm0 : (m:R) = 0 := (ZMod.natCast_eq_zero_iff m 16).2 (pow_dvd_pow 2 hr)
  let F (i : ℕ) := ((sourcePrefix m i : ℤ) : R)
  have D : Prefix m F := source_mod m (by omega)
  have h := backward_power D hm0 hm (by dsimp [M]; omega) (r-1) 0 (by dsimp [M]; omega)
  change weighted m F m = _ at h
  change ((numOne m (sourcePrefix m) : ℤ) : R) = _
  have cast : ((numOne m (sourcePrefix m) : ℤ) : R) = numOne m F := by
    simp only [numOne, Int.cast_sum, Int.cast_mul]
    rfl
  rw [cast, first_identity D, hm0, early_one D hm0 m (by omega) le_rfl,
    pow_zero_of_four_le (m+1) (by omega), h]
  simp only [mul_zero, zero_mul, zero_add]
  by_cases hp : r%2=0
  · rw [if_pos hp, if_neg (by omega)]
    decide
  · rw [if_neg hp, if_pos (by omega)]
    decide

/-- The quotient at 2k has the integer-prefix numerator and denominator m. -/
private theorem source_quotient (m : ℕ) (hm : 4 ≤ m) :
    let k := 2*m+1
    somos k (2*k) = ((numOne m (sourcePrefix m) : ℤ) : ℚ) / (m : ℚ) := by
  let k := 2*m+1
  change somos k (2*k) = _
  have hcast (i : ℕ) (hi : i < 2*k) : (sourcePrefix m i : ℚ) = somos k i := by
    obtain ⟨z, hz⟩ := SomosDivisibility.integer_prefix (by dsimp [k]; omega : 0 < k) hi
    change (z : ℚ) = somos k i at hz
    simp [sourcePrefix, show 2*m+1=k by rfl, ← hz]
  have hbase : somos k k = (m : ℚ) := by
    rw [← hcast k (by dsimp [k]; omega)]
    have h := early (source_data m hm) 0 (by omega : 0 ≤ m)
    have e : sourcePrefix m k = (m : ℤ) := by
      change block m (sourcePrefix m) 0 = _
      rw [h]
      ring
    exact_mod_cast e
  rw [SomosDivisibility.step (by dsimp [k]; omega) (by omega),
    show 2*k-k=k by omega, hbase, show k/2=m by dsimp [k]; omega]
  congr 1
  rw [show Icc 1 m = Ico 1 (m+1) by ext j; simp only [mem_Icc, mem_Ico]; omega,
    sum_Ico_eq_sum_range, show m+1-1=m by omega, numOne]
  push_cast
  apply sum_congr rfl
  intro j hj
  have jl := mem_range.mp hj
  unfold block
  rw [show 2*m+1+(2*m-j)=2*k-(1+j) by dsimp [k]; omega,
    show 2*m+1+(j+1)=k+(1+j) by dsimp [k]; omega, hcast _ (by dsimp [k]; omega),
    hcast _ (by dsimp [k]; omega)]

/-- For every r ≥ 4, the registered Somos sequence of order 2^(r+1)+1 fails at 2k. -/
theorem first_failure_at_double (r : ℕ) (hr : 4 ≤ r) :
    let k := 2^(r+1)+1
    (∀ n < 2*k, (somos k n).den = 1) ∧ (somos k (2*k)).den ≠ 1 := by
  let m := 2^r
  have hm16 : 16 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  let k := 2*m+1
  rw [show 2^(r+1)+1=k by dsimp [k, m]; rw [pow_succ, mul_comm]]
  constructor
  · intro n hn
    obtain ⟨z, hz⟩ := SomosDivisibility.integer_prefix (by dsimp [k]; omega : 0 < k) hn
    change (z : ℚ) = somos k n at hz
    rw [← hz, Rat.den_intCast]
  · intro hint
    rw [source_quotient m (by omega)] at hint
    have hd : (m : ℤ) ∣ numOne m (sourcePrefix m) :=
      (Rat.den_div_intCast_eq_one_iff _ _ (by omega)).mp
        (by simpa only [Int.cast_natCast] using hint)
    have h16 : (16 : ℤ) ∣ (m : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow (2:ℕ) hr)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (numOne m (sourcePrefix m)) 16).2
      (h16.trans hd)
    rw [first_numerator_residue r hr] at hz
    split at hz
    · exact (by decide : (8:R) ≠ 0) hz
    · exact (by decide : (12:R) ≠ 0) hz

end SomosPowerTwo

#print axioms SomosPowerTwo.first_numerator_residue
#print axioms SomosPowerTwo.first_failure_at_double
