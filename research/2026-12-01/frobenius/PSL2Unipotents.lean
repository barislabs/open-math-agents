import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
Trace-two matrices in SL₂ have the form `[1+a,b;c,1-a]` with `bc = -a²`.
If b vanishes, c is free and a vanishes. Otherwise a and b determine c.
The matrix minus the identity squares to zero. The trace-two matrices are
precisely the p-th roots in SL₂ in characteristic p. Passing to PSL₂ gives
a unique trace-two lift for each projective p-th root.

AI agents by Baris Ari
-/

namespace FrobeniusPSL2

open Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F]

/-- The determinant-one matrix with rows `(a,b)` and `(c,d)`. -/
private def sl2 (a b c d : F) (h : a * d - b * c = 1) : SL(2, F) :=
  ⟨!![a, b; c, d], by rwa [Matrix.det_fin_two_of]⟩

/-- The determinant equation read in coordinates. -/
private theorem det_eq (A : SL(2, F)) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 :=
  (Matrix.det_fin_two A.val).symm.trans A.prop

/-- The two coordinate charts for trace two, indexed by whether the upper-right entry is zero. -/
private def traceTwoMatrix : F ⊕ (F × Fˣ) → {A : SL(2, F) // trace A.val = 2}
  | .inl c => ⟨sl2 1 0 c 1 (by ring), by rw [sl2, Matrix.trace_fin_two_of]; ring⟩
  | .inr (a, b) =>
    ⟨sl2 (1 + a) b (-a ^ 2 / b) (1 - a) (by
        rw [mul_comm (b : F), div_mul_cancel₀ _ b.ne_zero]
        ring),
      by rw [sl2, Matrix.trace_fin_two_of]; ring⟩

/-- The trace-two parametrisation is bijective over any field. -/
private theorem traceTwoMatrix_bijective :
    Function.Bijective (traceTwoMatrix (F := F)) := by
  constructor
  · intro x y h
    have entry (i j : Fin 2) :=
      congrArg (fun A : {A : SL(2, F) // trace A.val = 2} => A.val i j) h
    rcases x with c | ⟨a, b⟩ <;> rcases y with c' | ⟨a', b'⟩
    · exact congrArg Sum.inl (entry 1 0)
    · exact (b'.ne_zero (entry 0 1).symm).elim
    · exact (b.ne_zero (entry 0 1)).elim
    · apply congrArg Sum.inr
      exact Prod.ext (add_left_cancel (entry 0 0)) (Units.ext (entry 0 1))
  · rintro ⟨A, htrace⟩
    let a := A 0 0 - 1
    have h00 : A 0 0 = 1 + a := by dsimp [a]; ring
    have h11 : A 1 1 = 1 - a := by
      rw [trace_fin_two, h00] at htrace
      linear_combination htrace
    have hbc : A 0 1 * A 1 0 = -a ^ 2 := by
      have hdet := det_eq A
      rw [h00, h11] at hdet
      linear_combination -hdet
    by_cases hb : A 0 1 = 0
    · have ha : a = 0 := by simpa [hb, pow_two] using hbc.symm
      refine ⟨Sum.inl (A 1 0), Subtype.ext (SpecialLinearGroup.ext _ _ fun i j => ?_)⟩
      fin_cases i <;> fin_cases j
      · change 1 = A 0 0
        simp [h00, ha]
      · exact hb.symm
      · rfl
      · change 1 = A 1 1
        simp [h11, ha]
    · refine ⟨Sum.inr (a, Units.mk0 _ hb),
        Subtype.ext (SpecialLinearGroup.ext _ _ fun i j => ?_)⟩
      fin_cases i <;> fin_cases j
      · exact h00.symm
      · rfl
      · change -a ^ 2 / A 0 1 = A 1 0
        exact (div_eq_iff hb).2 (by simpa only [mul_comm] using hbc.symm)
      · exact h11.symm

/-- There are exactly q² determinant-one matrices of trace two, including the identity. -/
theorem card_trace_two [Fintype F] :
    Nat.card {A : SL(2, F) // trace A.val = 2} = Fintype.card F ^ 2 := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ traceTwoMatrix_bijective),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq, pow_two]

/-- Subtracting the identity from a trace-two determinant-one matrix gives square zero. -/
theorem sub_one_sq_eq_zero {A : SL(2, F)} (htrace : trace A.val = 2) :
    (A.val - 1) ^ 2 = 0 := by
  have hcharpoly : A.val.charpoly = (Polynomial.X - 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two, htrace, A.prop, map_ofNat, map_one]
    ring
  simpa only [hcharpoly, map_pow, map_sub, Polynomial.aeval_X, map_one] using
    Matrix.aeval_self_charpoly A.val

/-- The p-th roots of unity in SL₂ in characteristic p are precisely the trace-two matrices. -/
theorem trace_two_iff_pow_ringChar [Fintype F] (A : SL(2, F)) :
    trace A.val = 2 ↔ A ^ ringChar F = 1 := by
  have hp := CharP.prime_ringChar F
  let : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  have hbinom :
      (A.val - 1) ^ ringChar F = A.val ^ ringChar F - 1 := by
    rw [sub_pow_char_of_commute (ringChar F) (Commute.one_right A.val), one_pow]
  constructor
  · intro ht
    have hnil : (A.val - 1) ^ ringChar F = 0 :=
      pow_eq_zero_of_le hp.two_le (sub_one_sq_eq_zero ht)
    exact Subtype.ext (sub_eq_zero.mp (hbinom.symm.trans hnil))
  · intro h
    have hnil : IsNilpotent (A.val - 1) :=
      ⟨_, by rw [hbinom, show A.val ^ ringChar F = 1 from congrArg Subtype.val h, sub_self]⟩
    have ht := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    simpa [Matrix.trace_sub, sub_eq_zero] using ht

/-- A trace-two matrix other than the identity has order p in characteristic p. -/
theorem orderOf_trace_two [Fintype F] {A : SL(2, F)}
    (htrace : trace A.val = 2) (hne : A ≠ 1) : orderOf A = ringChar F := by
  let : Fact (Nat.Prime (ringChar F)) := ⟨CharP.prime_ringChar F⟩
  exact orderOf_eq_prime ((trace_two_iff_pow_ringChar A).mp htrace) hne

/-- The determinant is unchanged by negating a two-by-two matrix. -/
private def negSL2 (A : SL(2, F)) : SL(2, F) :=
  ⟨-A.val, by rw [Matrix.det_neg, Fintype.card_fin, A.prop]; simp⟩

/-- The canonical map to the quotient by the centre. -/
abbrev project : SL(2, F) →* PSL(2, F) :=
  QuotientGroup.mk' (Subgroup.center (SL(2, F)))

/-- The centre of SL₂ consists of the two possible scalar signs. -/
theorem sl2_mem_center_iff (A : SL(2, F)) :
    A ∈ Subgroup.center (SL(2, F)) ↔ A.val = 1 ∨ A.val = -1 := by
  rw [SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, heq⟩
    rw [Fintype.card_fin, sq_eq_one_iff] at hr
    rcases hr with rfl | rfl
    · exact Or.inl (heq.symm.trans ((Matrix.scalar (Fin 2)).map_one))
    · exact Or.inr (heq.symm.trans (by rw [map_neg, map_one]))
  · rintro (h | h)
    · exact ⟨1, one_pow _, by simpa using h.symm⟩
    · exact ⟨-1, by simp, by simpa only [map_neg, map_one] using h.symm⟩

/-- Two lifts have the same projective image precisely when they differ by a sign. -/
theorem project_eq_iff (A B : SL(2, F)) :
    project A = project B ↔ B.val = A.val ∨ B.val = -A.val := by
  rw [QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases (sl2_mem_center_iff z).mp hz with h | h
    · left; simp [SpecialLinearGroup.coe_mul, h]
    · right; simp [SpecialLinearGroup.coe_mul, h]
  · rintro (h | h)
    · exact ⟨1, Subgroup.one_mem _, Subtype.ext (by simpa using h.symm)⟩
    · refine ⟨negSL2 1, (sl2_mem_center_iff _).mpr (Or.inr rfl), Subtype.ext ?_⟩
      change A.val * (-1) = B.val
      simpa using h.symm

/-- In characteristic two the projective quotient identifies only equal lifts. -/
theorem project_injective_char_two (h : ringChar F = 2) :
    Function.Injective (project (F := F)) := by
  have : CharP F 2 := ringChar.of_eq h
  intro A B hab
  rcases (project_eq_iff A B).mp hab with heq | heq
  · exact Subtype.ext heq.symm
  · exact Subtype.ext ((heq.trans (CharTwo.neg_eq _)).symm)

/-- The two signed traces are distinct in odd characteristic. -/
private theorem neg_two_ne_two (h : ringChar F ≠ 2) : -(2 : F) ≠ 2 :=
  fun heq => Ring.two_ne_zero h ((Ring.eq_self_iff_eq_zero_of_char_ne_two h).mp heq)

/-- In odd characteristic, a trace-two lift has a distinct trace-minus-two partner. -/
theorem trace_two_negative_lift (h : ringChar F ≠ 2) {A : SL(2, F)}
    (ht : trace A.val = 2) :
    ∃ B : SL(2, F), project B = project A ∧ trace B.val = -2 ∧ B ≠ A := by
  refine ⟨negSL2 A, ((project_eq_iff A _).2 (Or.inr rfl)).symm, ?_, ?_⟩
  · change trace (-A.val) = -2
    rw [Matrix.trace_neg, ht]
  · intro heq
    apply neg_two_ne_two h
    simpa [negSL2, Matrix.trace_neg, ht] using congrArg (fun B : SL(2, F) => trace B.val) heq

/-- Trace-two matrices give one lift for each characteristic-p root in PSL₂. -/
noncomputable def traceTwoEquivProjectiveRoots [Fintype F] :
    {A : SL(2, F) // trace A.val = 2} ≃ {x : PSL(2, F) // x ^ ringChar F = 1} := by
  have hp := CharP.prime_ringChar F
  let lift := fun A : {A : SL(2, F) // trace A.val = 2} =>
    (⟨project A.val, by rw [← map_pow, (trace_two_iff_pow_ringChar _).mp A.prop, map_one]⟩ :
      {x : PSL(2, F) // x ^ ringChar F = 1})
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro A B hab
    apply Subtype.ext
    have heq : project A.val = project B.val := congrArg Subtype.val hab
    by_cases htwo : ringChar F = 2
    · exact project_injective_char_two htwo heq
    · rcases (project_eq_iff A.val B.val).mp heq with hv | hv
      · exact Subtype.ext hv.symm
      · have ht : -(2 : F) = 2 := by simpa [hv, trace_neg, A.prop] using B.prop
        exact (neg_two_ne_two htwo ht).elim
  · rintro ⟨x, hx⟩
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(2, F))) x
    change project A ^ ringChar F = 1 at hx
    rw [← map_pow] at hx
    have hcent : A ^ ringChar F ∈ Subgroup.center (SL(2, F)) :=
      (QuotientGroup.eq_one_iff _).mp hx
    have make (B : SL(2, F)) (hpow : B.val ^ ringChar F = 1) (heq : project B = project A) :
        ∃ T, lift T = ⟨project A, by rw [← map_pow, hx]⟩ :=
      ⟨⟨B, (trace_two_iff_pow_ringChar B).mpr (Subtype.ext hpow)⟩, Subtype.ext heq⟩
    rcases (sl2_mem_center_iff _).mp hcent with h | h
    · exact make A h rfl
    · by_cases htwo : ringChar F = 2
      · have : CharP F 2 := ringChar.of_eq htwo
        exact make A (h.trans (CharTwo.neg_eq _)) rfl
      · refine make (negSL2 A) ?_ ((project_eq_iff A _).mpr (Or.inr rfl)).symm
        change (-A.val) ^ ringChar F = 1
        rw [(hp.odd_of_ne_two htwo).neg_pow, show A.val ^ ringChar F = -1 from h, neg_neg]

/-- Including the identity, PSL₂ has exactly q² roots of x^p = 1 in characteristic p. -/
theorem card_projective_pow_ringChar [Fintype F] :
    {x : PSL(2, F) | x ^ ringChar F = 1}.ncard = Fintype.card F ^ 2 :=
  (Nat.card_congr traceTwoEquivProjectiveRoots).symm.trans card_trace_two

/-- PSL₂ has exactly q² − 1 elements of order p in characteristic p. -/
theorem card_projective_orderOf_ringChar [Fintype F] :
    {x : PSL(2, F) | orderOf x = ringChar F}.ncard = Fintype.card F ^ 2 - 1 := by
  let : Fact (Nat.Prime (ringChar F)) := ⟨CharP.prime_ringChar F⟩
  have h :
      {x : PSL(2, F) | orderOf x = ringChar F} =
        {x : PSL(2, F) | x ^ ringChar F = 1} \ {1} := by
    ext x
    exact orderOf_eq_prime_iff
  rw [h, Set.ncard_sdiff_singleton_of_mem (by simp), card_projective_pow_ringChar]

/-- The characteristic-order contribution to the projective root count at any exponent. -/
theorem card_projective_orderOf_ringChar_pow [Fintype F] (n : ℕ) :
    {x : PSL(2, F) | orderOf x = ringChar F ∧ x ^ n = 1}.ncard =
      if ringChar F ∣ n then Fintype.card F ^ 2 - 1 else 0 := by
  have h (x : PSL(2, F)) : (orderOf x = ringChar F ∧ x ^ n = 1) ↔
      (orderOf x = ringChar F ∧ ringChar F ∣ n) := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    exact and_congr_right fun hx => by rw [hx]
  simp_rw [h]
  split_ifs with hn <;> simp [hn, card_projective_orderOf_ringChar]

end FrobeniusPSL2

#print axioms FrobeniusPSL2.card_trace_two
#print axioms FrobeniusPSL2.sub_one_sq_eq_zero
#print axioms FrobeniusPSL2.trace_two_iff_pow_ringChar
#print axioms FrobeniusPSL2.orderOf_trace_two
#print axioms FrobeniusPSL2.project
#print axioms FrobeniusPSL2.sl2_mem_center_iff
#print axioms FrobeniusPSL2.project_eq_iff
#print axioms FrobeniusPSL2.project_injective_char_two
#print axioms FrobeniusPSL2.trace_two_negative_lift
#print axioms FrobeniusPSL2.traceTwoEquivProjectiveRoots
#print axioms FrobeniusPSL2.card_projective_pow_ringChar
#print axioms FrobeniusPSL2.card_projective_orderOf_ringChar
#print axioms FrobeniusPSL2.card_projective_orderOf_ringChar_pow
