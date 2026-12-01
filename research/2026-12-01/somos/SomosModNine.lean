import OMAStatements.S_oeis_a101591

/-!
# Divisibility tests for the first two candidate failure positions in A101591

The opening section carries forward the prior checked scratch criterion.
The integer prefix provides the first numerator and the second numerator with its
leading cross term removed. If the first quotient is integral, twice its numerator
is congruent to that quotient modulo the second denominator, since `2m = (2m−1)+1`.
-/

namespace SomosDivisibility

open Finset OMA.S_oeis_a101591

/-- Each initial term of the source recurrence equals one. -/
private theorem initial {k i : ℕ} (h : i < k) : somos k i = 1 := by
  rw [somos.eq_1, dif_pos (Or.inl h)]

/-- The source recurrence with its indices summed directly. -/
private theorem step {k t : ℕ} (hk : 0 < k) (ht : k ≤ t) :
    somos k t = (∑ j ∈ Icc 1 (k / 2), somos k (t-j) * somos k (t-k+j)) / somos k (t-k) := by
  rw [somos.eq_1, dif_neg (by omega)]
  rw [sum_attach _ (fun j => somos k (t-j) * somos k (t-k+j))]

/-- Every term strictly before the endpoint `2k` is integral. -/
private theorem integer_prefix {k i : ℕ} (hk : 0 < k) (hi : i < 2*k) :
    somos k i ∈ (Int.castRingHom ℚ).range := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < k
    · rw [initial h]
      exact (Int.castRingHom ℚ).range.one_mem
    · rw [step hk (by omega), initial (show i-k < k by omega), div_one]
      apply (Int.castRingHom ℚ).range.sum_mem
      intro j hj
      obtain ⟨_, _⟩ := mem_Icc.mp hj
      exact (Int.castRingHom ℚ).range.mul_mem
        (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

/-- The first terms after the initial ones have denominators for the next two quotients. -/
private theorem base {k : ℕ} (hk : 8 ≤ k) :
    somos k k = (k/2 : ℕ) ∧ somos k (k+1) = (2*(k/2)-1 : ℕ) := by
  have first : somos k k = (k/2 : ℕ) := by
    rw [step (by omega) le_rfl, Nat.sub_self, initial (show 0 < k by omega), div_one]
    trans ∑ _j ∈ Icc 1 (k/2), (1 : ℚ)
    · apply sum_congr rfl
      intro j hj
      obtain ⟨_, _⟩ := mem_Icc.mp hj
      rw [initial (show k-j < k by omega), zero_add, initial (show j < k by omega), one_mul]
    · simp
  refine ⟨first, ?_⟩
  have split : Icc 1 (k/2) = insert 1 (Icc 2 (k/2)) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [step (by omega) (by omega), show k+1-k = 1 by omega, split,
    sum_insert (by simp), initial (show 1 < k by omega), div_one, Nat.add_sub_cancel, first,
    initial (show 1+1 < k by omega), mul_one]
  have ones : ∑ j ∈ Icc 2 (k/2), somos k (k+1-j) * somos k (1+j) = (k/2-1 : ℕ) := by
    trans ∑ _j ∈ Icc 2 (k/2), (1 : ℚ)
    · apply sum_congr rfl
      intro j hj
      obtain ⟨_, _⟩ := mem_Icc.mp hj
      rw [initial (show k+1-j < k by omega), initial (show 1+j < k by omega), one_mul]
    · simp
  rw [ones, ← Nat.cast_add]
  congr 1
  omega

/-- Characterise an integral rational quotient of two integers by divisibility. -/
private theorem quotient_den {n d : ℤ} (hd : d ≠ 0) :
    ((n : ℚ) / (d : ℚ)).den = 1 ↔ d ∣ n := by
  constructor
  · intro h
    have he := (Rat.den_eq_one_iff _).1 h
    rw [eq_div_iff (by exact_mod_cast hd)] at he
    refine ⟨((n : ℚ) / (d : ℚ)).num, ?_⟩
    rw [mul_comm]
    exact_mod_cast he.symm
  · rintro ⟨z, rfl⟩
    rw [Int.cast_mul, mul_div_cancel_left₀ _ (by exact_mod_cast hd), Rat.den_intCast]

/-- Two divisibility conditions on integer-prefix data, valid for all orders `k ≥ 8`. -/
theorem first_failure_criterion (k : ℕ) (hk : 8 ≤ k) :
    let m : ℤ := (k/2 : ℕ)
    let I : ℕ → ℤ := fun i => (somos k i).num
    let N₁ := ∑ j ∈ Icc 1 (k/2), I (2*k-j) * I (k+j)
    let C₂ := ∑ j ∈ Icc 2 (k/2), I (2*k+1-j) * I (k+1+j)
    ((somos k (2*k)).den = 1 ∧ (somos k (2*k+1)).den = 1) ↔
      m ∣ N₁ ∧ (2*m-1) ∣ (2*N₁*I (k+2) + C₂) := by
  dsimp only
  let m : ℤ := (k/2 : ℕ)
  let I (i : ℕ) := (somos k i).num
  let N₁ := ∑ j ∈ Icc 1 (k/2), I (2*k-j) * I (k+j)
  let C₂ := ∑ j ∈ Icc 2 (k/2), I (2*k+1-j) * I (k+1+j)
  change _ ↔ m ∣ N₁ ∧ (2*m-1) ∣ (2*N₁*I (k+2) + C₂)
  have cast_eq (i : ℕ) (hi : i < 2*k) : (I i : ℚ) = somos k i := by
    obtain ⟨z, hz⟩ := integer_prefix (by omega : 0 < k) hi
    change (z : ℚ) = somos k i at hz
    simp [I, ← hz]
  have hm : 4 ≤ m := by
    dsimp [m]
    exact_mod_cast (show 4 ≤ k/2 by omega)
  have d₁ : somos k (2*k) = (N₁ : ℚ) / (m : ℚ) := by
    rw [step (by omega) (by omega), show 2*k-k = k by omega, (base hk).1]
    congr 1
    unfold N₁
    push_cast
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, _⟩ := mem_Icc.mp hj
    rw [cast_eq _ (by omega), cast_eq _ (by omega)]
  have d₂ (h : (somos k (2*k)).den = 1) :
      somos k (2*k+1) = ((I (2*k)*I (k+2) + C₂ : ℤ) : ℚ) / ((2*m-1 : ℤ) : ℚ) := by
    have split : Icc 1 (k/2) = insert 1 (Icc 2 (k/2)) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [step (by omega) (by omega), show 2*k+1-k = k+1 by omega, (base hk).2, split,
      sum_insert (by simp), Nat.add_sub_cancel, ← (Rat.den_eq_one_iff _).1 h,
      show k+1+1 = k+2 by omega, ← cast_eq (k+2) (by omega)]
    unfold C₂
    push_cast [Nat.cast_sub (show 1 ≤ 2*(k/2) by omega)]
    congr 2
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, _⟩ := mem_Icc.mp hj
    rw [cast_eq _ (by omega), cast_eq _ (by omega)]
  have one : (somos k (2*k)).den = 1 ↔ m ∣ N₁ :=
    d₁ ▸ quotient_den (by omega)
  suffices two : (somos k (2*k)).den = 1 →
      ((somos k (2*k+1)).den = 1 ↔ (2*m-1) ∣ (2*N₁*I (k+2) + C₂)) by
    exact ⟨fun ⟨a, b⟩ => ⟨one.mp a, (two a).mp b⟩,
      fun ⟨a, b⟩ => ⟨one.mpr a, (two (one.mpr a)).mpr b⟩⟩
  intro h
  have he : N₁ = m * I (2*k) := by
    have e := (Rat.den_eq_one_iff _).1 h
    change (I (2*k) : ℚ) = _ at e
    rw [d₁, eq_div_iff (show (m : ℚ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega)),
      mul_comm] at e
    exact_mod_cast e.symm
  rw [d₂ h, quotient_den (by omega)]
  have diff : 2*N₁*I (k+2) + C₂ =
      (I (2*k)*I (k+2) + C₂) + (2*m-1)*(I (2*k)*I (k+2)) := by
    rw [he]
    ring
  rw [diff, dvd_add_left (dvd_mul_right _ _)]

end SomosDivisibility



/-!
# Lifting the first Somos numerator modulo nine

AI agents by Baris Ari.

For even orders with odd half-order divisible by nine, shift the first undivided
numerator against the preceding prefix term. The geometric part changes by a
factor of four. The middle square vanishes and the remaining coefficient is three.
Modulo three the late prefix satisfies a linear recurrence. For half-orders
m = 4n+1, multipliers indexed by i and i/2 telescope the signed endpoint sum.
The successive odd-weight pair sums are 2(n+1), so their total vanishes when
three divides m. This gives first failure at 2k for k congruent to 18 modulo 72.
-/

namespace SomosDivisibility

open Finset OMA.S_oeis_a101591

/-- Consecutive windows differ only in their two boundary terms. -/
private theorem sum_slide {R : Type} [AddCommMonoid R] {m : ℕ} (hm : 0 < m)
    (f g : ℕ → R) (h : ∀ j < m-1, f (j+1) = g j) :
    (∑ j ∈ range m, f j) + g (m-1) = (∑ j ∈ range m, g j) + f 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [sum_range_succ' f, sum_range_succ g]
  have shift : ∑ j ∈ range n, f (j+1) = ∑ j ∈ range n, g j :=
    sum_congr rfl fun j hj => h j (by simpa using hj)
  simp [shift, add_assoc, add_comm]

/-- Rewrite the original sum with indices starting at zero. -/
private theorem as_range {R : Type} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ j ∈ Icc 1 m, f j) = ∑ j ∈ range m, f (j+1) := by
  rw [show Icc 1 m = Ico 1 (m+1) by ext j; simp, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

variable {R : Type} [CommRing R]

/-- The undivided numerator at offset t from the order 2m. -/
private def numerator (F : ℕ → R) (m t : ℕ) : R :=
  ∑ j ∈ range m, F (2*m+t-(j+1)) * F (t+(j+1))

/-- The sliding sum of the left factors, in order 2m. -/
private def window (F : ℕ → R) (m t : ℕ) : R :=
  ∑ j ∈ range m, F (2*m+t-(j+1))

/-- When the half-order vanishes in the ring, even the middle term is geometric. -/
private theorem early_zero {F : ℕ → R} {m : ℕ} (hm : 4 ≤ m) (mzero : (m : R) = 0)
    (init : ∀ i < 2*m, F i = 1)
    (rec : ∀ t < 2*m, F (2*m+t) = numerator F m t) (t : ℕ) (ht : t ≤ m) :
    F (2*m+t) = 1-2^t := by
  have base : F (2*m) = 0 := by
    rw [← Nat.add_zero (2*m), rec 0 (by omega), numerator]
    calc
      _ = ∑ _j ∈ range m, (1 : R) := sum_congr rfl (by
        intro j hj
        have := mem_range.mp hj
        rw [init _ (by omega), init _ (by omega), mul_one])
      _ = 0 := by simp [mzero]
  have simple (s : ℕ) (hs : s ≤ m) : F (2*m+s) = window F m s := by
    rw [rec s (by omega), numerator, window]
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    by_cases hr : s+(j+1) < 2*m
    · rw [init _ hr, mul_one]
    · rw [show 2*m+s-(j+1) = 2*m by omega, base, zero_mul]
  induction t with
  | zero => simpa using base
  | succ t ih =>
    have shift := sum_slide (R:=R) (by omega : 0 < m)
      (fun j => F (2*m+(t+1)-(j+1))) (fun j => F (2*m+t-(j+1))) (by
        intro j _
        congr 1
        omega)
    change window F m (t+1) + F (2*m+t-(m-1+1)) =
      window F m t + F (2*m+(t+1)-(0+1)) at shift
    rw [← simple (t+1) ht, ← simple t (by omega), init (2*m+t-(m-1+1)) (by omega),
      show 2*m+(t+1)-(0+1) = 2*m+t by omega, ih (by omega)] at shift
    rw [pow_succ]
    linear_combination shift

/-- For odd half-order, a two-step window shift isolates the factor three modulo nine. -/
private theorem numerator_mod_nine {F : ℕ → ZMod 9} {m : ℕ} (hm : 4 ≤ m)
    (h9 : 9 ∣ m) (odd : Odd m) (init : ∀ i < 2*m, F i = 1)
    (rec : ∀ t < 2*m, F (2*m+t) = numerator F m t) :
    numerator F m (2*m) =
      3 * (F (4*m-1) - ∑ j ∈ range (m-1), F (4*m-2-j)) := by
  have mzero := (ZMod.natCast_eq_zero_iff m 9).2 h9
  have early := early_zero hm mzero init rec
  let b (i : ℕ) := F (2*m+i)
  have early' (i : ℕ) (hi : i ≤ m) : b i = 1-2^i := early i hi
  have geom (j : ℕ) (hj : j < m-1) : b (j+2) = 4*b j-3 := by
    rw [early' _ (by omega), early' _ (by omega), pow_add]
    ring
  have b1 : b 1 = -1 := by rw [early' 1 (by omega)]; ring
  have vanishes (p : ℕ) : 3*(1-((2:ZMod 9)^2)^p) = 0 ∧
      (1-((2:ZMod 9)^2)^p)^2 = 0 := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ]
      have nine : (9 : ZMod 9) = 0 := by decide
      exact ⟨by linear_combination 4*ih.1 - nine,
        by linear_combination 16*ih.2 - 8*ih.1 + nine⟩
  have bmid : 3*b (m-1) = 0 ∧ b (m-1)^2 = 0 := by
    obtain ⟨p, hp⟩ := odd
    rw [early' _ (by omega), show m-1 = 2*p by omega, pow_mul]
    exact vanishes p
  let f (j : ℕ) := F (4*m-(j+1)) * b (j+1)
  let g (j : ℕ) := F (4*m-1-(j+1)) * b j
  have prev : (∑ j ∈ range m, g j) = F (4*m-1) := by
    rw [show 4*m-1 = 2*m+(2*m-1) by omega, rec _ (by omega)]
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    dsimp [g, b]
    congr 2
    all_goals omega
  have slide := sum_slide (R:=ZMod 9) (by omega : 0 < m) f
    (fun j => 4*g j-3*F (4*m-2-j)) (by
      intro j hj
      dsimp [f, g]
      rw [geom j hj, show 4*m-(j+1+1) = 4*m-1-(j+1) by omega,
        show 4*m-2-j = 4*m-1-(j+1) by omega]
      ring)
  have gm : g (m-1) = b (m-1)^2 := by
    dsimp [g, b]
    rw [show 4*m-1-(m-1+1) = 2*m+(m-1) by omega, pow_two]
  have f0 : f 0 = -F (4*m-1) := by simp [f, b1]
  have gs : (∑ j ∈ range m, (4*g j-3*F (4*m-2-j))) =
      4*F (4*m-1) - 3*∑ j ∈ range m, F (4*m-2-j) := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, prev]
  rw [gs, f0, gm] at slide
  have tail : F (4*m-2-(m-1)) = b (m-1) := by
    dsimp [b]
    congr 1
    omega
  have full : (∑ j ∈ range m, F (4*m-2-j)) =
      (∑ j ∈ range (m-1), F (4*m-2-j)) + b (m-1) := by
    nth_rw 1 [show m = (m-1)+1 by omega]
    rw [sum_range_succ, tail]
  have nsum : numerator F m (2*m) = ∑ j ∈ range m, f j := by
    unfold numerator
    apply sum_congr rfl
    intro j _
    dsimp [f, b]
    congr 2
    omega
  rw [nsum]
  rw [tail, full, mul_add, bmid.1, bmid.2] at slide
  simp only [mul_zero, sub_zero, add_zero] at slide
  linear_combination slide

/-- The numerator at 2k, before dividing by the half-order, for an even order k = 2m. -/
def firstNumerator (m : ℕ) : ℤ :=
  numerator (fun i => (somos (2*m) i).num) m (2*m)

/-- The last prefix entry minus the sum of the m−1 entries immediately before it. -/
def tailDifference (m : ℕ) : ℤ :=
  (somos (2*m) (4*m-1)).num -
    ∑ j ∈ range (m-1), (somos (2*m) (4*m-2-j)).num

/-- The rational prefix agrees with the integer numerators before 4m. -/
private theorem prefix_cast {m i : ℕ} (hi : i < 4*m) :
    ((somos (2*m) i).num : ℚ) = somos (2*m) i := by
  obtain ⟨z,hz⟩ := integer_prefix (show 0 < 2*m by omega) (show i < 2*(2*m) by omega)
  change (z : ℚ) = somos (2*m) i at hz
  simp [← hz]

/-- Numerators up to offset 2m use only entries of the integer prefix. -/
private theorem prefix_numerator_cast {m t : ℕ} (ht : t ≤ 2*m) :
    ((numerator (fun i => (somos (2*m) i).num) m t : ℤ) : ℚ) =
      numerator (somos (2*m)) m t := by
  unfold numerator
  push_cast
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [prefix_cast (by omega), prefix_cast (by omega)]

/-- Map the integer prefix into any commutative ring. -/
private theorem prefix_recurrence (m : ℕ) (hm : 4 ≤ m) :
    let F (i : ℕ) : R := (somos (2*m) i).num
    (∀ i < 2*m, F i = 1) ∧ (∀ t < 2*m, F (2*m+t) = numerator F m t) := by
  dsimp only
  refine ⟨fun i hi => by simp [initial hi], fun t ht => ?_⟩
  let I (i : ℕ) := (somos (2*m) i).num
  have qr : (I (2*m+t) : ℚ) = ((numerator I m t : ℤ) : ℚ) := by
    change ((somos (2*m) (2*m+t)).num : ℚ) =
      ((numerator (fun i => (somos (2*m) i).num) m t : ℤ) : ℚ)
    rw [prefix_cast (by omega), step (by omega) (by omega),
      show 2*m+t-2*m = t by omega, initial ht, div_one,
      show 2*m/2 = m by omega, as_range, prefix_numerator_cast (by omega)]
    rfl
  have zr : I (2*m+t) = numerator I m t := by exact_mod_cast qr
  change (I (2*m+t) : R) = _
  rw [zr, numerator, numerator]
  push_cast
  rfl

/-- The first numerator modulo nine depends only on a linear statistic of the prefix. -/
theorem first_numerator_mod_nine (m : ℕ) (hm : 4 ≤ m)
    (h9 : 9 ∣ m) (odd : Odd m) :
    (firstNumerator m : ZMod 9) = 3 * (tailDifference m : ZMod 9) := by
  obtain ⟨init, rec⟩ := prefix_recurrence (R := ZMod 9) m hm
  simpa only [firstNumerator, tailDifference, numerator, Int.cast_sub, Int.cast_sum,
    Int.cast_mul] using numerator_mod_nine hm h9 odd init rec

/-- Exactly when the prime-power test modulo nine detects a first-position failure. -/
theorem nine_dvd_first_numerator_iff (m : ℕ) (hm : 4 ≤ m)
    (h9 : 9 ∣ m) (odd : Odd m) :
    (9 : ℤ) ∣ firstNumerator m ↔ (3 : ℤ) ∣ tailDifference m := by
  change ((9 : ℕ) : ℤ) ∣ firstNumerator m ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd (firstNumerator m) 9,
    first_numerator_mod_nine m hm h9 odd]
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (3 * tailDifference m) 9
  push_cast at h
  rw [h]
  omega

/-- For k ≡ 18 mod 36, a nonzero tail difference mod three gives first failure at 2k. -/
theorem first_failure_of_mod_nine (m : ℕ) (hm : 4 ≤ m) (h9 : 9 ∣ m)
    (odd : Odd m) (tail : ¬ (3 : ℤ) ∣ tailDifference m) :
    (∀ i < 4*m, (somos (2*m) i).den = 1) ∧ (somos (2*m) (4*m)).den ≠ 1 := by
  refine ⟨fun i hi => (Rat.den_eq_one_iff _).2 (prefix_cast hi), ?_⟩
  have eq : somos (2*m) (4*m) = (firstNumerator m : ℚ) / (m : ℚ) := by
    rw [step (by omega) (by omega), show 4*m-2*m = 2*m by omega,
      (base (show 8 ≤ 2*m by omega)).1, show 2*m/2 = m by omega, as_range,
      firstNumerator, prefix_numerator_cast le_rfl]
    congr 1
    unfold numerator
    apply sum_congr rfl
    intro j _
    congr 2
    omega
  intro h
  rw [eq, ← Int.cast_natCast, quotient_den (by omega)] at h
  exact tail ((nine_dvd_first_numerator_iff m hm h9 odd).1
    (dvd_trans (by exact_mod_cast h9) h))

section ModThree

private abbrev ModThree := ZMod 3

private def sign (i : ℕ) : ModThree := (-1)^i

/-- Squaring either sign gives one. -/
private theorem sign_sq (i : ℕ) : sign i^2 = 1 := by
  rw [sign, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

/-- The signed part of the preceding window, with the geometric prefix factored out. -/
private def signedWindow (F : ℕ → ModThree) (m s : ℕ) : ModThree :=
  ∑ j ∈ range (s+1), (-1 : ModThree)^j * F (2*m+2*s-j)

/-- Split a late prefix term into an ordinary window and its signed correction. -/
private theorem late_window {m : ℕ} {F : ℕ → ModThree}
    (init : ∀ i < 2*m, F i = 1)
    (rec : ∀ t < 2*m, F (2*m+t) = numerator F m t)
    (early : ∀ i ≤ m, F (2*m+i) = 1-(-1 : ModThree)^i)
    (s : ℕ) (hs : s < m) :
    F (3*m+s) = window F m (m+s) - signedWindow F m s := by
  rw [show 3*m+s = 2*m+(m+s) by omega, rec _ (by omega), numerator, window]
  let a := m-(s+1)
  have total : m = a+(s+1) := by dsimp [a]; omega
  have h : (∑ j ∈ range m, F (2*m+(m+s)-(j+1)) * F (m+s+(j+1))) -
      (∑ j ∈ range m, F (2*m+(m+s)-(j+1))) = -signedWindow F m s := by
    rw [← sum_sub_distrib]
    conv_lhs => rw [show range m = range (a+(s+1)) by rw [← total], sum_range_add]
    have zero : (∑ j ∈ range a, (F (2*m+(m+s)-(j+1)) *
        F (m+s+(j+1)) - F (2*m+(m+s)-(j+1)))) = 0 := by
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      rw [init (m+s+(j+1)) (by dsimp [a] at *; omega), mul_one, sub_self]
    rw [zero, zero_add, signedWindow, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    have right : m+s+(a+j+1) = 2*m+j := by omega
    have left : 2*m+(m+s)-(a+j+1) = 2*m+2*s-j := by omega
    rw [right, left, early j (by omega)]
    ring
  linear_combination h

/-- A signed window moves by three boundary terms and no interior terms. -/
private theorem signed_window_step (F : ℕ → ModThree) (m s : ℕ) :
    signedWindow F m (s+1) - signedWindow F m s =
      F (2*m+2*(s+1)) - F (2*m+2*(s+1)-1) - (-1 : ModThree)^s*F (2*m+s) := by
  unfold signedWindow
  rw [show s+1+1 = 2+s by omega, sum_range_add, sum_range_succ _ s]
  have interior : (∑ j ∈ range s, (-1 : ModThree)^(2+j) *
      F (2*m+2*(s+1)-(2+j))) =
      ∑ j ∈ range s, (-1 : ModThree)^j * F (2*m+2*s-j) := by
    apply sum_congr rfl
    intro j _
    rw [pow_add, neg_one_sq, one_mul]
    congr 2
    omega
  rw [interior, sum_range_succ _ 1, sum_range_succ _ 0]
  simp only [pow_zero, one_mul, pow_one, neg_one_mul, Nat.sub_zero, range_zero,
    sum_empty, zero_add]
  rw [show 2*m+2*s-s = 2*m+s by omega]
  ring

/-- The prefix beyond the middle obeys a linear recurrence modulo three. -/
private theorem late_step {m : ℕ} {F : ℕ → ModThree} (hm : 4 ≤ m)
    (init : ∀ i < 2*m, F i = 1)
    (rec : ∀ t < 2*m, F (2*m+t) = numerator F m t)
    (early : ∀ i ≤ m, F (2*m+i) = 1-(-1 : ModThree)^i)
    (s : ℕ) (hs : s+1 < m) :
    F (3*m+s+1) + F (3*m+s) =
      F (2*m+2*s+1) - F (2*m+2*s+2) + (1-(-1 : ModThree)^s) := by
  have shift := sum_slide (R:=ModThree) (by omega : 0 < m)
    (fun j => F (2*m+(m+(s+1))-(j+1)))
    (fun j => F (2*m+(m+s)-(j+1))) (by intro j _; congr 1; omega)
  change window F m (m+(s+1)) + F (2*m+(m+s)-(m-1+1)) =
    window F m (m+s) + F (2*m+(m+(s+1))-(0+1)) at shift
  rw [show 2*m+(m+s)-(m-1+1) = 2*m+s by omega,
    show 2*m+(m+(s+1))-(0+1) = 3*m+s by omega] at shift
  have before := late_window init rec early s (by omega)
  have after := late_window init rec early (s+1) hs
  have diff := signed_window_step F m s
  rw [show 2*m+2*(s+1) = 2*m+2*s+2 by omega,
    show 2*m+2*s+2-1 = 2*m+2*s+1 by omega, early s (by omega)] at diff
  rw [early s (by omega)] at shift
  have sq : ((-1 : ModThree)^s)^2 = 1 := sign_sq s
  have three : (3 : ModThree) = 0 := by decide
  change F (3*m+(s+1)) + F (3*m+s) = _
  linear_combination after - before + shift - diff - sq +
    (F (3*m+s)-1+(-1 : ModThree)^s)*three

/-- A linear recurrence and a single signed sum give the complete mod-nine test. -/
theorem linear_mod_nine_test (m : ℕ) (hm : 4 ≤ m) (h9 : 9 ∣ m) (odd : Odd m) :
    let B (i : ℕ) : ZMod 3 := (somos (2*m) (2*m+i)).num
    (∀ i ≤ m, B i = 1-(-1 : ZMod 3)^i) ∧
    (∀ s, s+1 < m → B (m+s+1) = B (2*s+1)-B (2*s+2)+1-(-1 : ZMod 3)^s-B (m+s)) ∧
    ((9 : ℤ) ∣ firstNumerator m ↔
      ∑ j ∈ range m, (-1 : ZMod 3)^j*B (2*m-2-j) = 0) := by
  dsimp only
  let F (i : ℕ) : ModThree := (somos (2*m) i).num
  let B (i : ℕ) : ModThree := F (2*m+i)
  obtain ⟨init, rec⟩ := prefix_recurrence (R := ModThree) m hm
  have mzero : (m : ModThree) = 0 :=
    (ZMod.natCast_eq_zero_iff m 3).2 (dvd_trans (by decide : 3 ∣ 9) h9)
  have early (i : ℕ) (hi : i ≤ m) : B i = 1-(-1 : ModThree)^i := by
    simpa only [show (2 : ModThree) = -1 by decide] using early_zero hm mzero init rec i hi
  refine ⟨early, ?_, ?_⟩
  · intro s hs
    change B (m+s+1) = B (2*s+1)-B (2*s+2)+1-(-1 : ModThree)^s-B (m+s)
    have h := late_step hm init rec early s hs
    have indices : B (m+s+1) + B (m+s) =
        B (2*s+1) - B (2*s+2) + (1-(-1 : ModThree)^s) := by
      simpa only [B, show 2*m+(m+s+1) = 3*m+s+1 by omega,
        show 2*m+(m+s) = 3*m+s by omega, ← Nat.add_assoc] using h
    linear_combination indices
  · have mid : B (m-1) = 0 := by
      obtain ⟨p, hp⟩ := odd
      rw [early _ (by omega), show m-1 = 2*p by omega, pow_mul]
      simp
    have midindex : F (4*m-2-(m-1)) = B (m-1) := by
      dsimp [B]
      congr 1
      omega
    have window_eq : window F m (m+(m-1)) = ∑ j ∈ range (m-1), F (4*m-2-j) := by
      have align : window F m (m+(m-1)) = ∑ j ∈ range m, F (4*m-2-j) := by
        unfold window
        apply sum_congr rfl
        intro j _
        congr 1
        omega
      rw [align]
      nth_rw 1 [show m = (m-1)+1 by omega]
      rw [sum_range_succ, midindex, mid, add_zero]
    have signed_eq : signedWindow F m (m-1) =
        ∑ j ∈ range m, (-1 : ModThree)^j*B (2*m-2-j) := by
      rw [signedWindow, show m-1+1 = m by omega]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      unfold B
      congr 2
      omega
    have tail : (tailDifference m : ModThree) = -signedWindow F m (m-1) := by
      have h := late_window init rec early (m-1) (by omega)
      rw [show 3*m+(m-1) = 4*m-1 by omega, window_eq] at h
      simp only [tailDifference, Int.cast_sub, Int.cast_sum]
      change F (4*m-1) - (∑ j ∈ range (m-1), F (4*m-2-j)) = _
      linear_combination h
    change _ ↔ (∑ j ∈ range m, (-1 : ModThree)^j*B (2*m-2-j)) = 0
    have cast_zero : (tailDifference m : ModThree) = 0 ↔ (3 : ℤ) ∣ tailDifference m :=
      ZMod.intCast_zmod_eq_zero_iff_dvd _ 3
    rw [nine_dvd_first_numerator_iff m hm h9 odd, ← cast_zero, tail, signed_eq, neg_eq_zero]

/-- The signs at successive even and odd indices are 1 and −1. -/
private theorem sign_pair (i : ℕ) : sign (2*i) = 1 ∧ sign (2*i+1) = -1 := by
  exact ⟨Even.neg_one_pow ⟨i, by omega⟩, Odd.neg_one_pow ⟨i, rfl⟩⟩

/-- Split a range of even length into consecutive pairs. -/
private theorem sum_pairs (f : ℕ → ModThree) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => f (2*i)+f (2*i+1)) n]
    ring

/-- The multiplier that telescopes the reversed late-prefix recurrence. -/
private def weight (i : ℕ) : ModThree :=
  if h : i ≤ 1 then 0
  else weight (i-1) + 1 - sign (i/2)*weight (i/2)
termination_by i
decreasing_by all_goals omega

@[simp] private theorem weight_zero : weight 0 = 0 := by rw [weight, dif_pos (by omega)]

@[simp] private theorem weight_one : weight 1 = 0 := by rw [weight, dif_pos (by omega)]

/-- Rewrite the weight recurrence as the coefficient of a single prefix entry. -/
private theorem weight_step (i : ℕ) (hi : 2 ≤ i) :
    weight i - weight (i-1) + sign (i/2)*weight (i/2) = 1 := by
  have h : weight i = _ := weight.eq_1 i
  rw [dif_neg (show ¬ i ≤ 1 by omega)] at h
  linear_combination h

/-- Telescoping against weight removes every coefficient from the reversed recurrence. -/
private theorem weighted_sum (n : ℕ) (hn : 2 ≤ n) (w : ℕ → ModThree)
    (support : ∀ i, n ≤ i → w i = 0)
    (rec : ∀ i, 1 ≤ i → i < n →
      w i-w (i+1)+sign i*(w (2*i)+w (2*i+1)) = sign i-1) :
    (∑ i ∈ range n, if 2 ≤ i then w i else 0) =
      ∑ i ∈ range n, weight i*(sign i-1) := by
  let a (i : ℕ) := weight i * w i
  let b (i : ℕ) := weight i * w (i+1)
  let c (i : ℕ) := sign (i/2)*weight (i/2)*w i
  have shift := sum_slide (R:=ModThree) (by omega : 0 < n)
    (fun i => weight (i-1)*w i) b (by intro i _; simp [b])
  have shifted : (∑ i ∈ range n, b i) = ∑ i ∈ range n, weight (i-1)*w i := by
    simpa [b, show n-1+1 = n by omega, support n le_rfl] using shift.symm
  have pairs : (∑ i ∈ range n, weight i*(sign i*(w (2*i)+w (2*i+1)))) =
      ∑ i ∈ range n, c i := by
    have paired : (∑ i ∈ range n, weight i*(sign i*(w (2*i)+w (2*i+1)))) =
        ∑ i ∈ range n, (c (2*i)+c (2*i+1)) := by
      apply sum_congr rfl
      intro i _
      dsimp [c]
      rw [show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega]
      ring
    rw [paired, ← sum_pairs, show 2*n = n+n by omega, sum_range_add]
    have zero : (∑ i ∈ range n, c (n+i)) = 0 := by
      apply sum_eq_zero
      intro i _
      simp [c, support (n+i) (by omega)]
    rw [zero, add_zero]
  have weighed :
      (∑ i ∈ range n, (a i-b i+weight i*(sign i*(w (2*i)+w (2*i+1))))) =
        ∑ i ∈ range n, weight i*(sign i-1) := by
    apply sum_congr rfl
    intro i hi
    by_cases h : 1 ≤ i
    · dsimp [a, b]
      linear_combination weight i * rec i h (mem_range.mp hi)
    · have : i = 0 := by omega
      simp [this, a, b]
  rw [sum_add_distrib, sum_sub_distrib, shifted, pairs, ← sum_sub_distrib,
    ← sum_add_distrib] at weighed
  refine Eq.trans ?_ weighed
  apply sum_congr rfl
  intro i _
  split_ifs with hi
  · dsimp [a, c]
    linear_combination -w i * weight_step i hi
  · rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> simp [a, c]

/-- Consecutive pairs of odd weights have a simple linear sum. -/
private theorem odd_weight_pair (n : ℕ) :
    weight (4*n+1)+weight (4*n+3) = 2*((n : ModThree)+1) := by
  have increment (i : ℕ) (hi : 1 ≤ i) :
      weight (2*i) = weight (2*i-1) + (1-sign i*weight i) ∧
      weight (2*i+1) = weight (2*i-1) + 2*(1-sign i*weight i) := by
    have even := weight_step (2*i) (by omega)
    have odd := weight_step (2*i+1) (by omega)
    rw [show (2*i)/2 = i by omega] at even
    rw [show (2*i+1)/2 = i by omega, show 2*i+1-1 = 2*i by omega] at odd
    exact ⟨by linear_combination even, by linear_combination even+odd⟩
  have three : (3 : ModThree) = 0 := by decide
  induction n with
  | zero =>
    have h := (increment 1 le_rfl).2
    simpa using h
  | succ n ih =>
    have h1 := (increment (2*n+1) (by omega)).2
    have h2 := (increment (2*n+2) (by omega)).2
    have h3 := (increment (2*n+3) (by omega)).2
    have h4 := increment (n+1) (by omega)
    have odd1 := (sign_pair n).2
    have even2 : sign (2*n+2) = 1 := by
      rw [show 2*n+2 = 2*(n+1) by omega, (sign_pair (n+1)).1]
    have odd3 : sign (2*n+3) = -1 := by
      rw [show 2*n+3 = 2*(n+1)+1 by omega, (sign_pair (n+1)).2]
    rw [odd1, show 2*(2*n+1)-1 = 4*n+1 by omega,
      show 2*(2*n+1)+1 = 4*n+3 by omega] at h1
    rw [even2, show 2*(2*n+2)-1 = 4*n+3 by omega,
      show 2*(2*n+2)+1 = 4*n+5 by omega] at h2
    rw [odd3, show 2*(2*n+3)-1 = 4*n+5 by omega,
      show 2*(2*n+3)+1 = 4*n+7 by omega] at h3
    have sum3 : weight (2*n+1)+weight (2*n+2)+weight (2*n+3) = 0 := by
      have e := h4.1
      have o := h4.2
      rw [show 2*(n+1)-1 = 2*n+1 by omega, show 2*(n+1) = 2*n+2 by omega] at e o
      rw [show 2*n+2+1 = 2*n+3 by omega] at o
      linear_combination e+o+(weight (2*n+1)+1-sign (n+1)*weight (n+1))*three
    rw [show 4*(n+1)+1 = 4*n+5 by omega, show 4*(n+1)+3 = 4*n+7 by omega,
      Nat.cast_succ]
    linear_combination ih+h1+2*h2+h3+2*sum3+
      (2-2*weight (2*n+2))*three

/-- Sum all the odd weights below 4n+1. -/
private theorem weight_forcing_sum (n : ℕ) :
    (∑ i ∈ range (4*n+1), weight i*(sign i-1)) = (n : ModThree)*(n+1) := by
  have minusTwo : (-1 : ModThree)-1 = 1 := by decide
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4*(n+1)+1 = 4*n+1+1+1+1+1 by omega,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    have even2 : sign (4*n+1+1) = 1 := by
      rw [show 4*n+1+1 = 2*(2*n+1) by omega, (sign_pair _).1]
    have even4 : sign (4*n+1+1+1+1) = 1 := by
      rw [show 4*n+1+1+1+1 = 2*(2*n+2) by omega, (sign_pair _).1]
    have odd1 : sign (4*n+1) = -1 := by
      rw [show 4*n+1 = 2*(2*n)+1 by omega, (sign_pair _).2]
    have odd3 : sign (4*n+1+1+1) = -1 := by
      rw [show 4*n+1+1+1 = 2*(2*n+1)+1 by omega, (sign_pair _).2]
    rw [even2, even4, odd1, odd3, minusTwo]
    have pair := odd_weight_pair n
    rw [Nat.cast_succ]
    linear_combination pair

/-- Equal parity can be read off from an even sum of the two indices. -/
private theorem sign_of_even_sum {i j n : ℕ} (h : i+j = 2*n) : sign i = sign j := by
  have e : sign i * sign j = 1 := by
    simpa only [sign, pow_add] using (congrArg sign h).trans (sign_pair n).1
  linear_combination sign j*e-sign i*sign_sq j

/-- The signed sum is one when m is 1 mod 4 and divisible by three. -/
private theorem signed_sum_one (n : ℕ) (hm : 4 ≤ 4*n+1) (h3 : 3 ∣ 4*n+1)
    (B : ℕ → ModThree) (early : ∀ i ≤ 4*n+1, B i = 1-sign i)
    (step : ∀ s, s+1 < 4*n+1 →
      B (4*n+1+s+1) = B (2*s+1)-B (2*s+2)+1-sign s-B (4*n+1+s)) :
    (∑ j ∈ range (4*n+1), sign j*B (2*(4*n+1)-2-j)) = 1 := by
  let m := 4*n+1
  change 4 ≤ m at hm
  change 3 ∣ m at h3
  change (∀ i ≤ m, B i = 1-sign i) at early
  change (∀ s, s+1 < m → B (m+s+1) =
    B (2*s+1)-B (2*s+2)+1-sign s-B (m+s)) at step
  change (∑ j ∈ range m, sign j*B (2*m-2-j)) = 1
  let v (i : ℕ) := if i < m then B (2*m-i)-(1-sign i) else 0
  let w (i : ℕ) := sign i*v i
  have support (i : ℕ) (hi : m ≤ i) : w i = 0 := by simp [w, v, Nat.not_lt.mpr hi]
  have reversed (i : ℕ) (hi : i ≤ 2*m) : B (2*m-i) = v i+1-sign i := by
    dsimp [v]
    split_ifs with h
    · ring
    · rw [early _ (by omega), sign_of_even_sum (n := m) (show (2*m-i)+i = 2*m by omega)]
      ring
  have wrec (i : ℕ) (hi : 1 ≤ i) (il : i < m) :
      w i-w (i+1)+sign i*(w (2*i)+w (2*i+1)) = sign i-1 := by
    let s := m-i-1
    have sl : s+1 < m := by dsimp [s]; omega
    have e := step s sl
    have same : sign s = sign i := sign_of_even_sum (n := 2*n) (by dsimp [s, m] at *; omega)
    rw [show m+s+1 = 2*m-i by dsimp [s]; omega,
      show m+s = 2*m-(i+1) by dsimp [s]; omega,
      show 2*s+1 = 2*m-(2*i+1) by dsimp [s]; omega,
      show 2*s+2 = 2*m-2*i by dsimp [s]; omega,
      reversed i (by omega), reversed (i+1) (by omega),
      reversed (2*i) (by omega), reversed (2*i+1) (by omega), same] at e
    have next : sign (i+1) = -sign i := by simp [sign, pow_succ]
    rw [next, (sign_pair i).1, (sign_pair i).2] at e
    dsimp [w]
    rw [next, (sign_pair i).1, (sign_pair i).2]
    linear_combination sign i*e-sign_sq i
  have zero_m : (m : ModThree) = 0 := (ZMod.natCast_eq_zero_iff m 3).2 h3
  have three : (3 : ModThree) = 0 := by decide
  have n_one : (n : ModThree)+1 = 0 := by
    dsimp [m] at zero_m
    push_cast at zero_m
    linear_combination zero_m-(n : ModThree)*three
  have weighted := weighted_sum m (by omega) w support wrec
  change (∑ i ∈ range m, if 2 ≤ i then w i else 0) =
    (∑ i ∈ range (4*n+1), weight i*(sign i-1)) at weighted
  rw [weight_forcing_sum, n_one, mul_zero] at weighted
  have shift : (∑ j ∈ range m, w (j+2)) = 0 := by
    let g (i : ℕ) := if 2 ≤ i then w i else 0
    have left : (∑ i ∈ range (2+m), g i) = ∑ j ∈ range m, w (j+2) := by
      rw [sum_range_add]
      simp only [sum_range_succ g 1, sum_range_succ g 0, range_zero, sum_empty]
      simp [g, Nat.add_comm]
    have right : (∑ i ∈ range (2+m), g i) = 0 := by
      rw [Nat.add_comm, sum_range_add]
      change (∑ i ∈ range m, if 2 ≤ i then w i else 0) + _ = 0
      rw [weighted]
      simp [g, support (m+1) (by omega), support m le_rfl, sum_range_succ]
    exact left.symm.trans right
  have baseline : (∑ j ∈ range m, (sign j-1)) = 1 := by
    change (∑ j ∈ range (4*n+1), (sign j-1)) = 1
    rw [show 4*n+1 = 2*(2*n)+1 by omega, sum_range_succ, (sign_pair _).1,
      sub_self, add_zero, sum_pairs]
    have e : (∑ i ∈ range (2*n), (sign (2*i)-1+(sign (2*i+1)-1))) =
        ∑ _i ∈ range (2*n), (-2 : ModThree) := by
      apply sum_congr rfl
      intro i _
      rw [(sign_pair i).1, (sign_pair i).2]
      ring
    rw [e]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination -n_one - (n : ModThree)*three
  have pointwise : (∑ j ∈ range m, sign j*B (2*m-2-j)) =
      ∑ j ∈ range m, (sign j-1+w (j+2)) := by
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    have sj : sign (j+2) = sign j := by simp [sign, pow_add]
    rw [show 2*m-2-j = 2*m-(j+2) by omega, reversed _ (by omega)]
    dsimp [w]
    rw [sj]
    linear_combination -sign_sq j
  rw [pointwise, sum_add_distrib, baseline, shift, add_zero]

/-- Every order k ≡ 18 mod 72 has its first noninteger at 2k. -/
theorem first_failure_eighteen_mod_seventy_two (k : ℕ) (hk : k % 72 = 18) :
    (∀ i < 2*k, (somos k i).den = 1) ∧ (somos k (2*k)).den ≠ 1 := by
  let m := k/2
  let n := m/4
  have m_eq : m = 4*n+1 := by dsimp [m, n]; omega
  have km : k = 2*m := by dsimp [m]; omega
  have hm : 4 ≤ m := by dsimp [m]; omega
  have h9 : 9 ∣ m := by dsimp [m]; omega
  have odd : Odd m := ⟨2*n, by omega⟩
  obtain ⟨early, late, test⟩ := linear_mod_nine_test m hm h9 odd
  have signed :
      (∑ j ∈ range m, sign j*((somos (2*m) (2*m+(2*m-2-j))).num : ModThree)) = 1 := by
    rw [m_eq] at early late ⊢
    exact signed_sum_one n (by omega) (by omega) _ early late
  have noNine : ¬ (9 : ℤ) ∣ firstNumerator m := by
    intro hn
    exact (by decide : (1 : ModThree) ≠ 0) (signed.symm.trans (test.mp hn))
  have fails := first_failure_of_mod_nine m hm h9 odd
    (fun h => noNine ((nine_dvd_first_numerator_iff m hm h9 odd).2 h))
  simpa only [km, show 2*(2*m) = 4*m by omega] using fails

end ModThree

end SomosDivisibility

#print axioms SomosDivisibility.first_failure_criterion
#print axioms SomosDivisibility.first_numerator_mod_nine
#print axioms SomosDivisibility.nine_dvd_first_numerator_iff
#print axioms SomosDivisibility.first_failure_of_mod_nine
#print axioms SomosDivisibility.linear_mod_nine_test
#print axioms SomosDivisibility.first_failure_eighteen_mod_seventy_two
