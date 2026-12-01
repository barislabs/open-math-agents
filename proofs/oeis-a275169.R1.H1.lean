import OMAReductions.R_oeis_a275169_R1

/-!
# Exceptions to x³ + 2y² + z² through 375565

Represent candidate sums by set bits. Shifting adds a summand and bitwise union
takes all choices. The kernel checks the resulting complement against the exception list.
-/

/-- All sums of a listed shift and a position already set in bits. -/
private def shiftUnion (shifts : List ℕ) (bits : ℕ) : ℕ :=
  shifts.foldr (fun t rest => (bits <<< t) ||| rest) 0

/-- A set bit corresponds exactly to a shifted position already set. -/
private lemma shiftUnion_spec (shifts : List ℕ) (bits n : ℕ) :
    (shiftUnion shifts bits).testBit n = true ↔
      ∃ t ∈ shifts, ∃ m, n = t + m ∧ bits.testBit m = true := by
  induction shifts with
  | nil => simp [shiftUnion]
  | cons t shifts ih =>
    have bit : (bits <<< t).testBit n = true ↔ ∃ m, n = t + m ∧ bits.testBit m = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨n - t, (Nat.add_sub_of_le h.1).symm, h.2⟩,
        fun ⟨m, hm, hb⟩ => ⟨by omega, by rwa [hm, Nat.add_sub_cancel_left]⟩⟩
    change ((bits <<< t) ||| shiftUnion shifts bits).testBit n = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, bit, ih]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- All candidate mixed-power sums within reach of the three bounded indices. -/
private def covered : ℕ :=
  shiftUnion ((List.range 73).map fun x => x^3)
    (shiftUnion ((List.range 434).map fun y => 2*y^2)
      (shiftUnion ((List.range 613).map fun z => z^2) 1))

/-- The bounded index ranges include all representations of sums through the endpoint. -/
private lemma covered_spec (n : ℕ) (hn : n ≤ 375565) : covered.testBit n = true ↔
    ∃ x y z : ℕ, n = x^3 + 2*y^2 + z^2 := by
  simp only [covered, shiftUnion_spec, List.mem_map, List.mem_range,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨_, ⟨x, _, rfl⟩, _, hx, _, ⟨y, _, rfl⟩, _, hy, _, ⟨z, _, rfl⟩, _, hz, rfl⟩
    exact ⟨x, y, z, by omega⟩
  · rintro ⟨x, y, z, rfl⟩
    have hx : x < 73 := lt_of_pow_lt_pow_left' 3 (by change x^3 < 389017; omega)
    have hy : y < 434 := lt_of_pow_lt_pow_left' 2 (by change y^2 < 188356; omega)
    have hz : z < 613 := lt_of_pow_lt_pow_left' 2 (by change z^2 < 375769; omega)
    exact ⟨_, ⟨x, hx, rfl⟩, 2*y^2 + z^2, by omega, _, ⟨y, hy, rfl⟩, z^2, rfl,
      _, ⟨z, hz, rfl⟩, 0, by simp, rfl⟩

/-- The positions in the complement of the represented sums. -/
private def exceptions : List ℕ :=
  [15, 21, 47, 53, 79, 85, 92, 111, 117, 120, 181, 183, 245, 309, 311, 335, 372, 373, 398,
   405, 421, 437, 447, 501, 565, 573, 629, 636, 645, 655, 693, 757, 791, 807, 820, 821, 853,
   869, 885, 888, 949, 967, 1013, 1045, 1077, 1141, 1205, 1223, 1269, 1271, 1303, 1461, 1555,
   1591, 1613, 1653, 2087, 2101, 2255, 2421, 2612, 2631, 2661, 2887, 2959, 3023, 3125, 3303,
   3445, 3535, 3557, 3661, 3821, 3836, 3893, 4047, 4207, 4311, 4405, 4495, 4668, 4887, 5053,
   5357, 5524, 6159, 6245, 6287, 6439, 6605, 6703, 6735, 7119, 7141, 7439, 7591, 7853, 7951,
   8021, 8191, 8231, 8399, 8583, 8709, 8933, 9191, 9365, 9829, 9933, 10074, 10277, 10479,
   11549, 11621, 12468, 12517, 13413, 13621, 14799, 15205, 15527, 15959, 16101, 16549, 16679,
   17919, 18047, 18381, 18453, 18789, 19237, 19655, 20775, 21477, 22023, 22373, 24375, 27357,
   27749, 28415, 31461, 33573, 33791, 35125, 35498, 37199, 48413, 48693, 52157, 53591, 60341,
   61599, 67367, 70421, 71573, 72031, 79911, 85877, 87781, 90663, 94053, 105223, 118399,
   125607, 154909, 169485, 174693, 183877, 201319, 202805, 243879, 248359, 345311, 375565]

set_option maxRecDepth 8192 in
/-- The list contains 174 distinct positive positions through 375565 and includes the endpoint. -/
private lemma exceptions_data : exceptions.Nodup ∧ exceptions.length = 174 ∧
    375565 ∈ exceptions ∧ ∀ n ∈ exceptions, 0 < n ∧ n ≤ 375565 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- The complement agrees with the exception positions in the entire bounded range. -/
private lemma certificate :
    let mask : ℕ := 2^375566 - 1
    (covered &&& mask) ^^^ mask = shiftUnion exceptions 1 := by
  decide +kernel

/-- An index in the bounded range is an exception exactly when no representation exists. -/
private lemma missing_iff (n : ℕ) (hn : n ≤ 375565) :
    n ∈ exceptions ↔ ¬ ∃ x y z : ℕ, n = x^3 + 2*y^2 + z^2 := by
  have h := congrArg (fun b : ℕ => b.testBit n) certificate
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_true (Nat.lt_succ_of_le hn), Bool.and_true] at h
  have hex : (shiftUnion exceptions 1).testBit n = true ↔ n ∈ exceptions := by
    simp [shiftUnion_spec, Nat.testBit_one_eq_true_iff_self_eq_zero]
  rw [← covered_spec n hn, ← hex, ← h]
  cases covered.testBit n <;> decide

/-- The exceptional set in the finite range has the stated size and includes its endpoint. -/
theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 := by
  have heq : {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ,
      n = x^3 + 2*y^2 + z^2} = (exceptions.toFinset : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · exact fun ⟨_, hn, hrep⟩ => (missing_iff n hn).mpr hrep
    · intro h
      obtain ⟨hp, hn⟩ := exceptions_data.2.2.2 n h
      exact ⟨hp, hn, (missing_iff n hn).mp h⟩
  constructor
  · rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup exceptions_data.1]
    exact exceptions_data.2.1
  · exact (missing_iff 375565 le_rfl).mp exceptions_data.2.2.1
