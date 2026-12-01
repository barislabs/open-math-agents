import SomosDivisibility

/-!
# A linear recurrence for the odd-order Somos divisibility tests

AI agents by Baris Ari

For order 2m+1, the first m+1 entries after the unit block are geometric
perturbations of one, as in section 2.1 of Hernández Juan's Somos note. In each
later prefix product the second factor lies in the unit or geometric block.
An ordinary window and a weighted window therefore give constant-work updates
over any residue ring. They also give the two endpoint divisibility tests.
-/

namespace SomosOdd
open Finset OMA.S_oeis_a101591

variable {R : Type} [CommRing R]

/-- First recurrence factor, indexed relative to the end of the unit block. -/
def block (m : ℕ) (F : ℕ → R) (t : ℕ) : R := F (2*m+1+t)

/-- The unweighted window of width m. -/
def window (m : ℕ) (F : ℕ → R) (t : ℕ) : R :=
  ∑ j ∈ range m, F (2*m+1+t-(j+1))

/-- The geometric window used beyond the first m+1 entries. -/
def weighted (m : ℕ) (F : ℕ → R) (s : ℕ) : R :=
  ∑ i ∈ range s, (2 : R)^i * block m F (2*s-1-i)

/-- The prefix data in any commutative ring. -/
structure Prefix (m : ℕ) (F : ℕ → R) : Prop where
  size : 4 ≤ m
  init : ∀ i < 2*m+1, F i = 1
  step : ∀ t < 2*m+1, block m F t =
    ∑ j ∈ range m, F (2*m+1+t-(j+1)) * F (t+(j+1))

/-- A consecutive window gains its new entry and loses its oldest entry. -/
theorem window_update (m : ℕ) (F : ℕ → R) (t : ℕ) (hm : 0 < m) :
    window m F (t+1) + F (2*m+1+t-m) = window m F t + block m F t := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change window (p+1) F (t+1) + F (2*(p+1)+1+t-(p+1)) =
    window (p+1) F t + block (p+1) F t
  unfold window block
  rw [sum_range_succ', sum_range_succ]
  have e : (∑ j ∈ range p, F (2*(p+1)+1+(t+1)-(j+1+1))) =
      ∑ j ∈ range p, F (2*(p+1)+1+t-(j+1)) := by
    apply sum_congr rfl
    intro j _
    congr 1
    omega
  rw [e, show 2*(p+1)+1+(t+1)-(0+1) = 2*(p+1)+1+t by omega]
  ac_rfl

/-- A two-position geometric shift adds two terms and drops one. -/
theorem weighted_update (m : ℕ) (F : ℕ → R) (s : ℕ) :
    weighted m F (s+1) + 2^(s+1) * block m F s =
      4*weighted m F s + block m F (2*s+1) + 2*block m F (2*s) := by
  have ex : (∑ i ∈ range (s+2), (2:R)^i * block m F (2*(s+1)-1-i)) =
      weighted m F (s+1) + 2^(s+1)*block m F s := by
    rw [show s+2 = (s+1)+1 by omega, sum_range_succ, weighted]
    rw [show 2*(s+1)-1-(s+1) = s by omega]
  rw [← ex, show s+2 = 2+s by omega, sum_range_add, weighted, mul_sum]
  have tail : (∑ i ∈ range s, (2:R)^(2+i)*block m F (2*(s+1)-1-(2+i))) =
      ∑ i ∈ range s, 4*(2^i*block m F (2*s-1-i)) := by
    apply sum_congr rfl
    intro i _
    rw [pow_add, show 2*(s+1)-1-(2+i) = 2*s-1-i by omega]
    ring
  rw [tail, sum_range_succ _ 1, sum_range_one]
  simp only [pow_zero, one_mul, pow_one, Nat.sub_zero]
  rw [show 2*(s+1)-1 = 2*s+1 by omega, show 2*s+1-1=2*s by omega]
  ring

variable {m : ℕ} {F : ℕ → R}

/-- In the early window, every second factor equals one. -/
private theorem early_window (D : Prefix m F) (t : ℕ) (ht : t ≤ m) :
    block m F t = window m F t := by
  rw [D.step t (by omega), window]
  apply sum_congr rfl
  intro j hj
  have jl := mem_range.mp hj
  rw [D.init (t+(j+1)) (by omega), mul_one]

/-- The early block has an exact geometric formula. -/
theorem early (D : Prefix m F) (t : ℕ) (ht : t ≤ m) :
    block m F t = 1 + ((m : R)-1)*2^t := by
  induction t with
  | zero =>
    rw [early_window D 0 (by omega), window]
    calc
      _ = ∑ _j ∈ range m, (1:R) := by
        apply sum_congr rfl
        intro j hj
        have jl := mem_range.mp hj
        exact D.init _ (by omega)
      _ = _ := by simp
  | succ t ih =>
    have h := window_update m F t (by have := D.size; omega)
    rw [← early_window D _ ht, ← early_window D t (by omega),
      D.init _ (by omega), ih (by omega)]
      at h
    rw [pow_succ]
    linear_combination h

/-- In the late prefix, only a suffix of second factors differs from one. -/
theorem late (D : Prefix m F) (s : ℕ) (hs : s ≤ m) :
    block m F (m+s) = window m F (m+s) + ((m : R)-1)*weighted m F s := by
  let A : R := (m : R)-1
  let a := m-s
  let L (j : ℕ) := F (2*m+1+(m+s)-(j+1))
  let V (j : ℕ) := if a ≤ j then 2^(j-a)*L j else 0
  have decompose : (∑ j ∈ range m, L j * F (m+s+(j+1))) =
      (∑ j ∈ range m, L j) + A * ∑ j ∈ range m, V j := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    by_cases h : a ≤ j
    · have idx : m+s+(j+1) = 2*m+1+(j-a) := by dsimp [a] at *; omega
      rw [idx]
      change L j * block m F (j-a) = _
      rw [early D _ (by dsimp [a] at *; omega)]
      simp only [V, if_pos h]
      dsimp [A]
      ring
    · rw [D.init (m+s+(j+1)) (by dsimp [a] at *; omega), mul_one]
      simp [V, h]
  have suffix : (∑ j ∈ range m, V j) = weighted m F s := by
    rw [show range m = range (a+s) by congr 1; dsimp [a]; omega, sum_range_add]
    have zero : (∑ j ∈ range a, V j) = 0 := by
      apply sum_eq_zero
      intro j hj
      exact if_neg (Nat.not_le.mpr (mem_range.mp hj))
    rw [zero, zero_add]
    -- The split changes only the index range.
    apply sum_congr rfl
    intro i hi
    have il := mem_range.mp hi
    simp only [V, Nat.le_add_right, if_true, Nat.add_sub_cancel_left, L, block]
    congr 2
    dsimp [a]
    omega
  rw [D.step _ (by omega)]
  change (∑ j ∈ range m, L j * F (m+s+(j+1))) = _
  rw [decompose, suffix]
  rfl

/-- The ordinary first numerator, formed from the integer prefix. -/
def numOne (m : ℕ) (F : ℕ → R) : R :=
  ∑ j ∈ range m, block m F (2*m+1-(j+1)) * block m F (j+1)

/-- The second numerator with its first cross term removed. -/
def numTail (m : ℕ) (F : ℕ → R) : R :=
  ∑ j ∈ range (m-1), block m F (2*m+2-(j+2)) * block m F (j+3)

/-- The weighted first numerator without its leading coefficient. -/
private theorem weighted_endpoint (m : ℕ) (F : ℕ → R) :
     (∑ j ∈ range m, (2:R)^(j+1) * block m F (2*m+1-(j+1))) =
       4*weighted m F m + 2*block m F (2*m) - 2^(m+1)*block m F m := by
  have h := weighted_update m F m
  rw [weighted, sum_range_succ'] at h
  simp only [pow_zero, one_mul, Nat.sub_zero] at h
  rw [show 2*(m+1)-1 = 2*m+1 by omega] at h
  linear_combination h

/-- The first numerator needs only the last prefix term and one geometric window. -/
theorem first_identity (D : Prefix m F) :
    numOne m F = 2*(m:R)*block m F (2*m) +
      3*((m:R)-1)*weighted m F m -
      (1+((m:R)-1)*2^(m+1))*block m F m := by
  have h : numOne m F = window m F (2*m+1) + ((m:R)-1)*
      ∑ j ∈ range m, 2^(j+1)*block m F (2*m+1-(j+1)) := by
    rw [numOne, window, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    rw [early D (j+1) (by omega)]
    rw [show F (2*m+1+(2*m+1)-(j+1)) = block m F (2*m+1-(j+1)) by
      unfold block; congr 1; omega]
    ring
  have w := window_update m F (2*m) (by have := D.size; omega)
  rw [show 2*m+1+2*m-m = 2*m+1+m by omega] at w
  change window m F (2*m+1) + block m F m = _ at w
  have l := late D m le_rfl
  rw [show m+m=2*m by omega] at l
  rw [h, weighted_endpoint]
  linear_combination w - l

/-- The second numerator is a correction to the first and to the ordinary window. -/
theorem second_identity (D : Prefix m F) :
    numTail m F = 4*numOne m F - 3*window m F (2*m+1) -
      (1+((m:R)-1)*2^(m+2))*block m F (m+1) +
      (block m F (m+1)-1-((m:R)-1)*2^(m+1))*block m F (m+2) := by
  let A : R := (m:R)-1
  let B := block m F
  let t (j : ℕ) := B (2*m-j)*(1+A*2^(j+3))
  let d := (B (m+1)-1-A*2^(m+1))*B (m+2)
  have hm := D.size
  have E (j : ℕ) (hj : j < m) :
      t j = 4*(B (2*m-j)*B (j+1)) - 3*B (2*m-j) := by
    dsimp only [t, B]
    rw [early D (j+1) (by omega), show j+3=(j+1)+2 by omega, pow_add]
    dsimp [A]
    ring
  have tail : numTail m F = (∑ j ∈ range (m-1), t j) + d := by
    obtain ⟨p, hp⟩ : ∃ p : ℕ, m-1=p+1 := ⟨m-2, by omega⟩
    rw [numTail, hp, sum_range_succ, sum_range_succ]
    have eq : (∑ j ∈ range p, block m F (2*m+2-(j+2))*block m F (j+3)) =
        ∑ j ∈ range p, t j := by
      apply sum_congr rfl
      intro j hj
      have jl := mem_range.mp hj
      rw [show 2*m+2-(j+2)=2*m-j by omega, early D (j+3) (by omega)]
    rw [eq, show p+3=m+1 by omega, show 2*m+2-(p+2)=m+2 by omega]
    dsimp only [t, d, B]
    rw [show 2*m-p=m+2 by omega, show p+3=m+1 by omega]
    ring
  have total : (∑ j ∈ range m, t j) = 4*numOne m F-3*window m F (2*m+1) := by
    rw [numOne, window, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    rw [E j jl, show 2*m+1-(j+1)=2*m-j by omega]
    congr 2
    unfold B block
    congr 1
    omega
  rw [show range m=range ((m-1)+1) by congr 1; omega, sum_range_succ] at total
  have last : t (m-1) = B (m+1)*(1+A*2^(m+2)) := by
    dsimp only [t]
    rw [show 2*m-(m-1)=m+1 by omega, show m-1+3=m+2 by omega]
  rw [last] at total
  rw [tail]
  change _ = 4*numOne m F - 3*window m F (2*m+1) -
    (1+A*2^(m+2))*B (m+1) + d
  linear_combination total

/-- Reindex a closed positive interval as a zero-based range. -/
private theorem sum_interval {R : Type} [AddCommMonoid R] (a m : ℕ) (f : ℕ → R) :
    (∑ j ∈ Icc a m, f j) = ∑ j ∈ range (m+1-a), f (a+j) := by
  rw [show Icc a m = Ico a (m+1) by ext j; simp only [mem_Icc, mem_Ico]; omega]
  exact sum_Ico_eq_sum_range f a (m+1)

/-- The integer prefix of the registered rational sequence, indexed absolutely. -/
def sourcePrefix (m i : ℕ) : ℤ := (somos (2*m+1) i).num

/-- An integral prefix term equals its numerator. -/
private theorem source_cast (m i : ℕ) (hi : i < 2*(2*m+1)) :
    (sourcePrefix m i : ℚ) = somos (2*m+1) i := by
  obtain ⟨z, hz⟩ := SomosDivisibility.integer_prefix (by omega : 0 < 2*m+1) hi
  change (z : ℚ) = somos (2*m+1) i at hz
  simp [sourcePrefix, ← hz]

/-- The registered sequence supplies the data for the odd-order block recurrence. -/
theorem source_data (m : ℕ) (hm : 4 ≤ m) : Prefix m (sourcePrefix m) := by
  refine ⟨hm, ?_, ?_⟩
  · intro i hi
    simp [sourcePrefix, SomosDivisibility.initial hi]
  intro t ht
  let k := 2*m+1
  have hstep := SomosDivisibility.step (by dsimp [k]; omega : 0 < k)
    (show k ≤ k+t by omega)
  rw [show k+t-k=t by omega, SomosDivisibility.initial (show t<k from ht), div_one,
    show k/2=m by dsimp [k]; omega, sum_interval] at hstep
  have len : m+1-1=m := by omega
  rw [len] at hstep
  apply (Int.cast_inj (α:=ℚ)).mp
  change (sourcePrefix m (k+t) : ℚ) =
    ((∑ j ∈ range m, sourcePrefix m (k+t-(j+1))*sourcePrefix m (t+(j+1)) : ℤ) : ℚ)
  rw [source_cast m _ (by dsimp [k] at *; omega), hstep]
  push_cast
  apply sum_congr rfl
  intro j hj
  have jl := mem_range.mp hj
  rw [show 1+j=j+1 by omega, source_cast, source_cast] <;> dsimp [k] at * <;> omega

/-- Relate the two range sums to the checked source criterion. -/
private theorem source_numerators (m : ℕ) (hm : 4 ≤ m) :
    let k := 2*m+1
    let F := sourcePrefix m
    ((somos k (2*k)).den = 1 ∧ (somos k (2*k+1)).den = 1) ↔
      (m : ℤ) ∣ numOne m F ∧ (2*(m:ℤ)-1) ∣
        2*numOne m F*block m F 2 + numTail m F := by
  dsimp only
  let k := 2*m+1
  let F := sourcePrefix m
  have half : k/2=m := by dsimp [k]; omega
  have h := SomosDivisibility.first_failure_criterion k (by dsimp [k]; omega)
  dsimp only at h
  rw [half] at h
  have first : (∑ j ∈ Icc 1 m, F (2*k-j)*F (k+j)) = numOne m F := by
    rw [sum_interval, show m+1-1=m by omega, numOne]
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    unfold block
    congr 2 <;> dsimp [k] <;> omega
  have second : (∑ j ∈ Icc 2 m, F (2*k+1-j)*F (k+1+j)) = numTail m F := by
    rw [sum_interval, show m+1-2=m-1 by omega, numTail]
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    unfold block
    congr 2 <;> dsimp [k] <;> omega
  change _ ↔ (m : ℤ) ∣ (∑ j ∈ Icc 1 m, F (2*k-j)*F (k+j)) ∧ (2*(m:ℤ)-1) ∣
    2*(∑ j ∈ Icc 1 m, F (2*k-j)*F (k+j))*F (k+2) +
      (∑ j ∈ Icc 2 m, F (2*k+1-j)*F (k+1+j)) at h
  rw [first, second] at h
  exact h

/-- The first test after dropping a multiple of the first denominator. -/
def firstTest (m : ℕ) : ℤ :=
  let F := sourcePrefix m
  let A : ℤ := (m:ℤ)-1
  3*A*weighted m F m - (1+A*2^(m+1))*block m F m

/-- The second test after dropping a multiple of the second denominator. -/
def secondTest (m : ℕ) : ℤ :=
  let F := sourcePrefix m
  let A : ℤ := (m:ℤ)-1
  let N := 2*(m:ℤ)*block m F (2*m) + firstTest m
  2*N - 3*window m F (2*m+1) - (1+A*2^(m+2))*block m F (m+1) +
    (block m F (m+1)-1-A*2^(m+1))*block m F (m+2)

/-- An exact pair of modular tests for both candidate failure positions of odd order. -/
theorem source_criterion (m : ℕ) (hm : 4 ≤ m) :
    let k := 2*m+1
    ((somos k (2*k)).den = 1 ∧ (somos k (2*k+1)).den = 1) ↔
      (m : ℤ) ∣ firstTest m ∧ (2*(m:ℤ)-1) ∣ secondTest m := by
  dsimp only
  have D := source_data m hm
  have test := source_numerators m hm
  dsimp only at test
  rw [test]
  have n : numOne m (sourcePrefix m) = 2*(m:ℤ)*block m (sourcePrefix m) (2*m) +
      firstTest m := by
    rw [first_identity D, firstTest]
    ring
  have first : (m:ℤ) ∣ numOne m (sourcePrefix m) ↔ (m:ℤ) ∣ firstTest m := by
    rw [n, show 2*(m:ℤ)*block m (sourcePrefix m) (2*m) =
      (m:ℤ)*(2*block m (sourcePrefix m) (2*m)) by ring, dvd_add_right (dvd_mul_right _ _)]
  have e : 2*numOne m (sourcePrefix m)*block m (sourcePrefix m) 2 +
      numTail m (sourcePrefix m) = secondTest m +
        (2*(m:ℤ)-1)*(4*numOne m (sourcePrefix m)) := by
    rw [second_identity D, early D 2 (by omega), secondTest, ← n]
    ring
  rw [first, e, dvd_add_left (dvd_mul_right _ _)]

/-- Integrality at both positions is exactly the counterexample condition for H2. -/
theorem remaining_odd_iff :
    (∀ k : ℕ, 8 ≤ k → Odd k → k%6 ≠ 5 →
      (somos k (2*k)).den = 1 → (somos k (2*k+1)).den ≠ 1) ↔
    (∀ m : ℕ, 4 ≤ m → m%3 ≠ 2 →
      ¬ ((m:ℤ) ∣ firstTest m ∧ (2*(m:ℤ)-1) ∣ secondTest m)) := by
  constructor
  · intro h m hm hr hd
    have pair := (source_criterion m hm).2 hd
    exact h (2*m+1) (by omega) ⟨m, by omega⟩ (by omega) pair.1 pair.2
  · intro h k hk ho hr h1 h2
    obtain ⟨m, rfl⟩ := ho
    exact h m (by omega) (by omega) ((source_criterion m (by omega)).1 ⟨h1, h2⟩)

/-- The constant term of the first test after reducing the parameter modulo m. -/
def firstConstant (m : ℕ) : ℤ := (1-2^(m+1))*(1-2^m)

/-- The first test is a weighted window and a constant modulo its denominator. -/
theorem first_test_congruence (m : ℕ) (hm : 4 ≤ m) :
    (m : ℤ) ∣ firstTest m ↔
      (m : ℤ) ∣ 3*weighted m (sourcePrefix m) m + firstConstant m := by
  let W := weighted m (sourcePrefix m) m
  have eq : firstTest m = -(3*W+firstConstant m) + (m:ℤ)*
      (3*W - 2^m - 2^(m+1) + (2-(m:ℤ))*2^m*2^(m+1)) := by
    rw [firstTest, early (source_data m hm) m le_rfl, firstConstant]
    dsimp [W]
    ring
  rw [eq, dvd_add_left (dvd_mul_right _ _), dvd_neg]

/-- One of the two geometric factors of the constant vanishes modulo three. -/
theorem three_dvd_firstConstant (m : ℕ) : (3 : ℤ) ∣ firstConstant m := by
  change ((3 : ℕ) : ℤ) ∣ firstConstant m
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast [firstConstant]
  have sq : (2 : ZMod 3)^2 = 1 := by decide
  rcases Nat.even_or_odd m with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [show m = 2*u by omega, pow_mul, sq, one_pow, sub_self, mul_zero]
  · rw [show m+1 = 2*(u+1) by omega, pow_mul, sq, one_pow, sub_self, zero_mul]

/-- On k = 6u+1, the first denominator test cancels one factor of three exactly. -/
theorem first_test_three_factor (u : ℕ) (hu : 4 ≤ 3*u) :
    ((3*u : ℕ) : ℤ) ∣ firstTest (3*u) ↔
      (u : ℤ) ∣ weighted (3*u) (sourcePrefix (3*u)) (3*u) + firstConstant (3*u)/3 := by
  have factor := Int.ediv_mul_cancel (three_dvd_firstConstant (3*u))
  rw [first_test_congruence _ hu]
  rw [show 3*weighted (3*u) (sourcePrefix (3*u)) (3*u)+firstConstant (3*u) =
    3*(weighted (3*u) (sourcePrefix (3*u)) (3*u)+firstConstant (3*u)/3) by
    rw [mul_add, mul_comm 3 (firstConstant (3*u)/3), factor]]
  push_cast
  exact mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)

/-- At order 6u+1, the first modulus can be reduced from 3u to u. -/
theorem source_criterion_three_factor (u : ℕ) (hu : 4 ≤ 3*u) :
    let m := 3*u
    let k := 2*m+1
    ((somos k (2*k)).den = 1 ∧ (somos k (2*k+1)).den = 1) ↔
      (u : ℤ) ∣ weighted m (sourcePrefix m) m + firstConstant m/3 ∧
      (2*(m:ℤ)-1) ∣ secondTest m := by
  dsimp only
  have h := source_criterion (3*u) hu
  dsimp only at h
  rw [h, first_test_three_factor u hu]

/-- Modulo a power of two dividing m, only the first r weights contribute. -/
theorem first_test_two_power (m r : ℕ) (hm : 4 ≤ m) (hr : r ≤ m)
    (h : 2^r ∣ m) :
    (firstTest m : ZMod (2^r)) =
      -1 - 3*∑ i ∈ range r, (2 : ZMod (2^r))^i *
        ((block m (sourcePrefix m) (2*m-1-i) : ℤ) : ZMod (2^r)) := by
  have m0 : (m : ZMod (2^r)) = 0 := (ZMod.natCast_eq_zero_iff m (2^r)).2 h
  have power0 : (2 : ZMod (2^r))^r = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_self (2^r))
  have zero (i : ℕ) (hi : r ≤ i) : (2 : ZMod (2^r))^i = 0 := by
    rw [show i=r+(i-r) by omega, pow_add, power0, zero_mul]
  have tail : (∑ j ∈ range (m-r), (2 : ZMod (2^r))^(r+j) *
      ((block m (sourcePrefix m) (2*m-1-(r+j)) : ℤ) : ZMod (2^r))) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [zero _ (by omega), zero_mul]
  rw [firstTest, early (source_data m hm) m le_rfl, weighted]
  push_cast
  rw [m0, zero m hr, zero (m+1) (by omega),
    show range m=range (r+(m-r)) by congr 1; omega, sum_range_add, tail, add_zero]
  ring

end SomosOdd

#print axioms SomosOdd.first_identity
#print axioms SomosOdd.second_identity
#print axioms SomosOdd.source_criterion
#print axioms SomosOdd.remaining_odd_iff
#print axioms SomosOdd.first_test_congruence
#print axioms SomosOdd.first_test_three_factor
#print axioms SomosOdd.source_criterion_three_factor
#print axioms SomosOdd.first_test_two_power
