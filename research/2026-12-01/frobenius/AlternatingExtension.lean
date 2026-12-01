import AlternatingRoots
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
Subgroup indices constrain the cofactor of a possible alternating-group equality.
When twice the cofactor fits in the degree, every cycle length divides the root exponent.
In odd prime-power degree the point stabiliser forces the full cycle to be a root,
and its cycle type is already large enough.

AI agents by Baris Ari
-/

namespace FrobeniusAlternating

open Equiv Equiv.Perm

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A positive group order has a positive cofactor. -/
private theorem cofactor_pos {G : Type} [Group G] [Finite G] {n k : ℕ}
    (hcard : Nat.card G = n * k) : 0 < k := by
  have h := Nat.card_pos (α := G)
  rw [hcard] at h
  exact Nat.pos_of_ne_zero (fun hk => by simp [hk] at h)

/-- The order identity in the symmetric group doubles the alternating cofactor. -/
private theorem factorial_eq_two_mul [Nontrivial α] {n k : ℕ}
    (hcard : Nat.card (alternatingGroup α) = n * k) :
    (Fintype.card α).factorial = 2 * (n * k) := by
  rw [← Fintype.card_perm, ← Nat.card_eq_fintype_card, ← two_mul_nat_card_alternatingGroup, hcard]

/-- A subgroup index divides the cofactor precisely when the exponent divides its order. -/
theorem index_dvd_cofactor_iff {G : Type} [Group G] [Finite G] {n k : ℕ} (hn : 0 < n)
    (hcard : Nat.card G = n * k) (H : Subgroup G) : H.index ∣ k ↔ n ∣ Nat.card H := by
  constructor
  · rintro ⟨r, hr⟩
    have hi := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H))
    refine ⟨r, Nat.eq_of_mul_eq_mul_right hi ?_⟩
    rw [H.card_mul_index, hcard, hr]
    ac_rfl
  · rintro ⟨r, hr⟩
    refine ⟨r, Nat.eq_of_mul_eq_mul_left hn ?_⟩
    rw [← hcard, ← H.card_mul_index, hr]
    ac_rfl

/-- Stabilising an (r)-subset supplies a proper subgroup of binomial index. -/
theorem exists_subgroup_index_choose {r : ℕ} (hα : 3 ≤ Fintype.card α) (hr : 0 < r)
    (hrd : r < Fintype.card α) :
    ∃ H : Subgroup (alternatingGroup α), H ≠ ⊤ ∧ H.index = (Fintype.card α).choose r := by
  have hd : r < Nat.card α := by simpa only [Nat.card_eq_fintype_card] using hrd
  have : MulAction.IsPretransitive (alternatingGroup α) (Set.powersetCard α r) :=
    Set.powersetCard.isPretransitive_alternatingGroup (by
      simpa only [Nat.card_eq_fintype_card] using hα)
  have : Nontrivial (Set.powersetCard α r) := Set.powersetCard.nontrivial' hr hd
  let s : Set.powersetCard α r := Classical.choice inferInstance
  let H := MulAction.stabilizer (alternatingGroup α) s
  have hi : H.index = Nat.card (Set.powersetCard α r) :=
    MulAction.index_stabilizer_of_transitive _ _
  refine ⟨H, fun h => ?_, ?_⟩
  · exact (Nat.ne_of_gt Finite.one_lt_card) (hi.symm.trans (Subgroup.index_eq_one.mpr h))
  · rw [hi, Set.powersetCard.card, Nat.card_eq_fintype_card]

/-- A binomial coefficient dividing the cofactor supplies a proper-subgroup witness. -/
theorem proper_subgroup_of_choose_dvd {n k r : ℕ} (hn : 0 < n)
    (hcard : Nat.card (alternatingGroup α) = n * k) (hα : 3 ≤ Fintype.card α)
    (hr : 0 < r) (hrd : r < Fintype.card α) (h : (Fintype.card α).choose r ∣ k) :
    ∃ H : Subgroup (alternatingGroup α), H ≠ ⊤ ∧ n ∣ Nat.card H := by
  obtain ⟨H, hH, hi⟩ := exists_subgroup_index_choose hα hr hrd
  exact ⟨H, hH, (index_dvd_cofactor_iff hn hcard H).mp (hi ▸ h)⟩

/-- Two distinct positive factors occur separately in the factorial. -/
private theorem mul_dvd_factorial_of_ne {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (had : a ≤ d) (hbd : b ≤ d) (hab : a ≠ b) : a * b ∣ d.factorial := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hsub : {a, b} ⊆ Finset.range d := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
    omega
  rw [Nat.factorial_eq_prod_range_add_one]
  simpa only [Finset.prod_pair (by omega : a ≠ b)] using
    Finset.prod_dvd_prod_of_subset _ _ (fun i => i + 1) hsub

/-- Above degree five an even factor fits into the factorial alongside any positive factor. -/
private theorem mul_even_dvd_factorial {d t a : ℕ} (hd : 6 ≤ d) (ht : 0 < t)
    (hte : Even t) (htd : t ≤ d) (ha : 0 < a) (had : a ≤ d) :
    a * t ∣ d.factorial := by
  by_cases h : a = t
  · subst a
    obtain ⟨b, hb⟩ := hte
    by_cases hs : t ≤ 4
    · have cases : t = 2 ∨ t = 4 := by omega
      rcases cases with rfl | rfl
      · exact (show 2 * 2 ∣ Nat.factorial 6 by decide).trans (Nat.factorial_dvd_factorial hd)
      · exact (show 4 * 4 ∣ Nat.factorial 6 by decide).trans (Nat.factorial_dvd_factorial hd)
    have htb : t ∣ (t - 1).factorial := by
      rw [hb, ← two_mul]
      apply mul_dvd_factorial_of_ne <;> omega
    have he := Nat.factorial_succ (t - 1)
    rw [show t - 1 + 1 = t by omega] at he
    have ht' := Nat.mul_dvd_mul_left t htb
    rw [← he] at ht'
    exact ht'.trans (Nat.factorial_dvd_factorial htd)
  · exact mul_dvd_factorial_of_ne ha ht had htd h

/-- A small cofactor makes every even permutation an (n)-th root. -/
theorem exponent_dvd_of_small_cofactor [Nontrivial α] {n k : ℕ}
    (hα : 6 ≤ Fintype.card α) (hk : 0 < k)
    (hcard : Nat.card (alternatingGroup α) = n * k) (hsmall : 2 * k ≤ Fintype.card α) :
    Monoid.exponent (alternatingGroup α) ∣ n := by
  have hfac : (Fintype.card α).factorial = n * (2 * k) := by
    rw [factorial_eq_two_mul hcard]
    ac_rfl
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro g
  apply (alternatingGroup α).subtype_injective
  change (g.val ^ n : Perm α) = 1
  rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, Multiset.lcm_dvd]
  intro a ha
  have had := (Multiset.le_sum_of_mem ha).trans (sum_cycleType_le g.val)
  have hpos : 0 < a := lt_of_lt_of_le (by decide) (two_le_of_mem_cycleType ha)
  have hh := mul_even_dvd_factorial hα (by omega) (even_two_mul k) hsmall hpos had
  rw [hfac] at hh
  exact (Nat.dvd_of_mul_dvd_mul_right (by omega) hh)

/-- A single odd cycle works whenever its centraliser size fits twice the cofactor. -/
theorem strict_root_count_of_odd_cycle [Nontrivial α] {n k a : ℕ}
    (hk : 0 < k) (hcard : Nat.card (alternatingGroup α) = n * k)
    (ha : 2 ≤ a) (haα : a ≤ Fintype.card α) (ho : Odd a) (hd : a ∣ n)
    (hsmall : (Fintype.card α - a).factorial * a ≤ 2 * k) :
    n < {x : alternatingGroup α | x ^ n = 1}.ncard := by
  refine strict_root_count_of_cycle_type (m := {a}) hk hcard
    (by simp) (by simpa) (by simpa) ?_ (by simpa) ?_
  · simpa using ho.add_odd (show Odd (1 : ℕ) from odd_one)
  · simpa using hsmall

/-- If the cofactor lacks the full odd prime-power degree, the root exponent contains it. -/
private theorem degree_dvd_exponent_of_prime_pow {d n k p j : ℕ} (hp : p.Prime)
    (hp₂ : p ≠ 2) (hj : 0 < j) (hd : d = p ^ j)
    (hn : 0 < n) (hk : 0 < k) (hc : d.factorial = 2 * (n * k)) (hcofactor : ¬ d ∣ k) :
    d ∣ n := by
  have hlt : p ^ (j - 1) < p ^ j := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hfac := mul_dvd_factorial_of_ne (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos)
    hlt.le (le_refl _) hlt.ne
  rw [← pow_add, ← hd, hc] at hfac
  have hp₂' : ¬ p ∣ 2 := fun h =>
    hp₂ ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  rw [hp.pow_dvd_iff_le_factorization (by positivity),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (Nat.mul_ne_zero hn.ne' hk.ne'),
    Nat.factorization_mul hn.ne' hk.ne', Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp₂', zero_add] at hfac
  rw [hd, hp.pow_dvd_iff_le_factorization hk.ne'] at hcofactor
  rw [hd, hp.pow_dvd_iff_le_factorization hn.ne']
  omega

/-- Every odd prime-power degree at least seven is excluded from the remaining simple leaf. -/
theorem odd_prime_power_degree_strict_roots [Nontrivial α] {n p j : ℕ}
    (hα : 7 ≤ Fintype.card α) (hp : p.Prime) (hp₂ : p ≠ 2) (hj : 0 < j)
    (hdeg : Fintype.card α = p ^ j)
    (hn : 0 < n) (hd : n ∣ Nat.card (alternatingGroup α))
    (hproper : ¬ ∃ H : Subgroup (alternatingGroup α), H ≠ ⊤ ∧ n ∣ Nat.card H)
    (hexp : ¬ Monoid.exponent (alternatingGroup α) ∣ n) :
    n < {x : alternatingGroup α | x ^ n = 1}.ncard := by
  obtain ⟨k, hcard⟩ := hd
  have hk := cofactor_pos hcard
  have hcofactor : ¬ Fintype.card α ∣ k := fun h => hproper
    (proper_subgroup_of_choose_dvd hn hcard (by omega) (r := 1) (by decide)
      (by omega) (by simpa using h))
  have hbig : Fintype.card α < 2 * k := by
    by_contra! h
    exact hexp (exponent_dvd_of_small_cofactor (by omega) hk hcard h)
  have hpn := degree_dvd_exponent_of_prime_pow hp hp₂ hj hdeg hn hk
    (factorial_eq_two_mul hcard) hcofactor
  have ho : Odd (Fintype.card α) := hdeg ▸ (hp.odd_of_ne_two hp₂).pow
  apply strict_root_count_of_odd_cycle hk hcard (by omega) (le_refl _) ho hpn
  simpa using hbig.le

/-- Arithmetic necessary for a pair to survive the subgroup and single-cycle-type bounds. -/
def ArithmeticObstruction (d n k : ℕ) : Prop :=
  d < 2 * k ∧
    (∀ r, 0 < r → r < d → ¬ d.choose r ∣ k) ∧
    ∀ m : Multiset ℕ, m ≠ 0 → m.sum ≤ d → (∀ a ∈ m, 2 ≤ a) →
      Even (m.sum + m.card) → m.lcm ∣ n →
      2 * k < (d - m.sum).factorial * m.prod * ∏ a ∈ m.toFinset, (m.count a).factorial

/-- Any alternating-group pair still needing a proof must satisfy the arithmetic obstruction. -/
theorem arithmetic_obstruction_of_root_bound [Nontrivial α] {n k : ℕ}
    (hα : 6 ≤ Fintype.card α) (hn : 0 < n)
    (hcard : Nat.card (alternatingGroup α) = n * k)
    (hproper : ¬ ∃ H : Subgroup (alternatingGroup α), H ≠ ⊤ ∧ n ∣ Nat.card H)
    (hexp : ¬ Monoid.exponent (alternatingGroup α) ∣ n)
    (hbound : {x : alternatingGroup α | x ^ n = 1}.ncard ≤ n) :
    ArithmeticObstruction (Fintype.card α) n k := by
  have hk := cofactor_pos hcard
  refine ⟨lt_of_not_ge fun h => hexp (exponent_dvd_of_small_cofactor hα hk hcard h),
    fun r hr hrd h => hproper (proper_subgroup_of_choose_dvd hn hcard (by omega) hr hrd h),
    fun m hm hs hmin he hd => lt_of_not_ge fun h => ?_⟩
  exact hbound.not_gt (strict_root_count_of_cycle_type hk hcard hm hs hmin he hd h)

/-- Any arithmetic exclusion of the obstruction proves the strict root inequality. -/
theorem strict_root_count_of_no_obstruction [Nontrivial α] {n k : ℕ}
    (hα : 6 ≤ Fintype.card α) (hn : 0 < n)
    (hcard : Nat.card (alternatingGroup α) = n * k)
    (hproper : ¬ ∃ H : Subgroup (alternatingGroup α), H ≠ ⊤ ∧ n ∣ Nat.card H)
    (hexp : ¬ Monoid.exponent (alternatingGroup α) ∣ n)
    (harith : ¬ ArithmeticObstruction (Fintype.card α) n k) :
    n < {x : alternatingGroup α | x ^ n = 1}.ncard := by
  by_contra! hbound
  exact harith (arithmetic_obstruction_of_root_bound hα hn hcard hproper hexp hbound)

end FrobeniusAlternating

#print axioms FrobeniusAlternating.index_dvd_cofactor_iff
#print axioms FrobeniusAlternating.exists_subgroup_index_choose
#print axioms FrobeniusAlternating.ArithmeticObstruction
#print axioms FrobeniusAlternating.proper_subgroup_of_choose_dvd
#print axioms FrobeniusAlternating.exponent_dvd_of_small_cofactor
#print axioms FrobeniusAlternating.strict_root_count_of_odd_cycle
#print axioms FrobeniusAlternating.odd_prime_power_degree_strict_roots
#print axioms FrobeniusAlternating.arithmetic_obstruction_of_root_bound
#print axioms FrobeniusAlternating.strict_root_count_of_no_obstruction
