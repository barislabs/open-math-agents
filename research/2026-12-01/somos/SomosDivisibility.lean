import OMAStatements.S_oeis_a101591

/-!
# Divisibility tests for the first two candidate failure positions in A101591

The integer prefix provides the first numerator and the second numerator with its
leading cross term removed. If the first quotient is integral, twice its numerator
is congruent to that quotient modulo the second denominator, since `2m = (2m−1)+1`.
-/

namespace SomosDivisibility

open Finset OMA.S_oeis_a101591

/-- Each initial term of the source recurrence equals one. -/
theorem initial {k i : ℕ} (h : i < k) : somos k i = 1 := by
  rw [somos.eq_1, dif_pos (Or.inl h)]

/-- The source recurrence with its indices summed directly. -/
theorem step {k t : ℕ} (hk : 0 < k) (ht : k ≤ t) :
    somos k t = (∑ j ∈ Icc 1 (k / 2), somos k (t-j) * somos k (t-k+j)) / somos k (t-k) := by
  rw [somos.eq_1, dif_neg (by omega)]
  rw [sum_attach _ (fun j => somos k (t-j) * somos k (t-k+j))]

/-- Every term strictly before the endpoint `2k` is integral. -/
theorem integer_prefix {k i : ℕ} (hk : 0 < k) (hi : i < 2*k) :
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

#print axioms SomosDivisibility.first_failure_criterion
