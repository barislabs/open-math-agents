import Mathlib

/-! Affine switches between two colour matchings in a finite-field table. -/

open scoped BigOperators

namespace H2AffineMatchingOrbits

variable {K : Type*} [Field K]

theorem switch {m₁ m₂ k₁ k₂ x y : K} (h₂ : m₂ ≠ 0)
    (sameColumn : m₁*x+k₁ = m₂*y+k₂) :
    y = (m₁/m₂)*x + (k₁-k₂)/m₂ := by
  field_simp [h₂]
  linear_combination -sameColumn

theorem dilation_iterate (a c x : K) (n : ℕ) :
    (fun z : K => c+a*(z-c))^[n] x = c+a^n*(x-c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    ring

theorem affine_about_fixed {a b : K} (h : a ≠ 1) (x : K) :
    a*x+b = b/(1-a) + a*(x-b/(1-a)) := by
  have nonzero : (1:K)-a ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp [nonzero]
  ring

theorem dilation_return {a c x : K} (h : x ≠ c) (n : ℕ) :
    (fun z : K => c+a*(z-c))^[n] x = x ↔ a^n = 1 := by
  rw [dilation_iterate]
  constructor
  · intro back
    have eq : (a^n-1)*(x-c) = 0 := by linear_combination back
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr h))
  · intro one
    rw [one]
    ring

theorem translation_iterate (a x : K) (n : ℕ) :
    (fun z : K => z+a)^[n] x = x+(n:K)*a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
    ring

open Polynomial

/-- A short return in any of the three cross-ratios forces a root of
one of these polynomials. -/
noncomputable def orderTest (K : Type*) [Field K] (j : ℕ) : Fin 3 → Polynomial K :=
  ![X^j-1, (1-X)^j-1, X^j-(X-1)^j]

private theorem orderTest_ne_zero {j : ℕ} (hj : 0 < j) (i : Fin 3) :
    orderTest K j i ≠ 0 := by
  intro zero
  fin_cases i
  · have bad := congrArg (Polynomial.eval (0 : K)) zero
    simp [orderTest, Nat.ne_of_gt hj] at bad
  · have bad := congrArg (Polynomial.eval (1 : K)) zero
    simp [orderTest, Nat.ne_of_gt hj] at bad
  · have bad := congrArg (Polynomial.eval (1 : K)) zero
    simp [orderTest, Nat.ne_of_gt hj] at bad

private theorem orderTest_degree (j : ℕ) (i : Fin 3) : (orderTest K j i).natDegree ≤ j := by
  have pow_le {p : Polynomial K} (hp : p.natDegree ≤ 1) : (p^j).natDegree ≤ j :=
    le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left j hp)
  have x_pow : ((X : Polynomial K)^j).natDegree ≤ j := pow_le (by simp)
  have pos_neg : ((1 : Polynomial K)-X).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_sub_le ..) (by simp)
  have neg_pos : ((X : Polynomial K)-1).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_sub_le ..) (by simp)
  fin_cases i
  · exact (Polynomial.natDegree_sub_le ..).trans (max_le x_pow (by simp))
  · exact (Polynomial.natDegree_sub_le ..).trans (max_le (pow_le pos_neg) (by simp))
  · exact (Polynomial.natDegree_sub_le ..).trans (max_le x_pow (pow_le neg_pos))

/-- The same three multipliers can avoid returns at all specified lengths.
Each test excludes at most its length many roots per multiplier. -/
theorem exists_multipliers_avoiding [Fintype K] (lengths : Finset ℕ) (m : ℕ)
    (bounded : ∀ j ∈ lengths, j ≤ m) (large : 2+3*lengths.card*m < Fintype.card K) :
    ∃ g : K, g ≠ 0 ∧ g ≠ 1 ∧ ∀ j ∈ lengths, 0 < j →
      g^j ≠ 1 ∧ (1-g)^j ≠ 1 ∧ (g/(g-1))^j ≠ 1 := by
  classical
  let indices := lengths ×ˢ (Finset.univ : Finset (Fin 3))
  let roots (z : ℕ × Fin 3) := (orderTest K z.1 z.2).roots.toFinset
  let bad := ({0,1} : Finset K) ∪ indices.biUnion roots
  have each : ∀ z ∈ indices, (roots z).card ≤ m := by
    intro z hz
    have less := bounded z.1 (Finset.mem_product.mp hz).1
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans ((orderTest_degree z.1 z.2).trans less))
  have count : bad.card ≤ 2+3*lengths.card*m := by
    have some := Finset.card_biUnion_le_card_mul indices roots m each
    have size : indices.card = lengths.card*3 := by simp [indices]
    have first : ({0,1} : Finset K).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    calc
      bad.card ≤ ({0,1} : Finset K).card + (indices.biUnion roots).card := Finset.card_union_le ..
      _ ≤ 2+(lengths.card*3)*m := Nat.add_le_add first.le (size ▸ some)
      _ = _ := by ring
  obtain ⟨g, _, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < (Finset.univ : Finset K).card by simpa using count.trans_lt large)
  have g₀ : g ≠ 0 := fun eq => outside (by simp [bad, eq])
  have g₁ : g ≠ 1 := fun eq => outside (by simp [bad, eq])
  refine ⟨g, g₀, g₁, ?_⟩
  intro j selected positive
  have no_root (i : Fin 3) : (orderTest K j i).eval g ≠ 0 := by
    intro eq
    apply outside
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨(j,i), Finset.mem_product.mpr ⟨selected, Finset.mem_univ _⟩, ?_⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (orderTest_ne_zero positive i)).mpr eq)
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    exact no_root 0 (by simp [orderTest, eq])
  · intro eq
    exact no_root 1 (by simp [orderTest, eq])
  · intro eq
    rw [div_pow, div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr g₁)), one_mul] at eq
    exact no_root 2 (by simp [orderTest, eq])

theorem exists_long_orbit_multipliers [Fintype K] (m : ℕ) (large : 2+3*m*m < Fintype.card K) :
    ∃ g : K, g ≠ 0 ∧ g ≠ 1 ∧ ∀ j : ℕ, 0 < j → j < m →
      g^j ≠ 1 ∧ (1-g)^j ≠ 1 ∧ (g/(g-1))^j ≠ 1 := by
  obtain ⟨g, h₀, h₁, avoid⟩ := exists_multipliers_avoiding (K := K) (Finset.range m) m
    (fun _ hz => (Finset.mem_range.mp hz).le) (by simpa using large)
  exact ⟨g, h₀, h₁, fun j pos short => avoid j (Finset.mem_range.mpr short) pos⟩

/-- In prime fields only divisor lengths of the unit group order need tests. -/
theorem exists_large_orders (q : ℕ) [Fact q.Prime] (m : ℕ)
    (large : 2+3*(q-1).divisors.card*m < q) :
    ∃ g : ZMod q, g ≠ 0 ∧ g ≠ 1 ∧
      m ≤ orderOf g ∧ m ≤ orderOf (1-g) ∧ m ≤ orderOf (g/(g-1)) := by
  have nz : 0 < q-1 := Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt
  let lengths : Finset ℕ := (q-1).divisors.filter (fun j => j < m)
  have size : lengths.card ≤ (q-1).divisors.card := Finset.card_filter_le ..
  have bound : 2+3*lengths.card*m < Fintype.card (ZMod q) := by
    rw [ZMod.card]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 3 size)) 2).trans_lt large
  obtain ⟨g, h₀, h₁, avoid⟩ := exists_multipliers_avoiding (K := ZMod q) lengths m
    (fun _ hj => (Finset.mem_filter.mp hj).2.le) bound
  have prove {x : ZMod q} (nonzero : x ≠ 0) (never : ∀ j ∈ lengths, 0 < j → x^j ≠ 1) : m ≤ orderOf x := by
    by_contra! short
    have membership : orderOf x ∈ lengths := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨ZMod.orderOf_dvd_card_sub_one nonzero, nz.ne'⟩, short⟩
    have pos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, nz, ZMod.pow_card_sub_one_eq_one nonzero⟩).orderOf_pos
    exact never _ membership pos (pow_orderOf_eq_one x)
  refine ⟨g, h₀, h₁, ?_, ?_, ?_⟩
  · exact prove h₀ (fun j hj pos => (avoid j hj pos).1)
  · exact prove (sub_ne_zero.mpr h₁.symm) (fun j hj pos => (avoid j hj pos).2.1)
  · exact prove (div_ne_zero h₀ (sub_ne_zero.mpr h₁)) (fun j hj pos => (avoid j hj pos).2.2)

#print axioms switch
#print axioms affine_about_fixed
#print axioms dilation_return
#print axioms translation_iterate
#print axioms exists_multipliers_avoiding
#print axioms exists_long_orbit_multipliers
#print axioms exists_large_orders

end H2AffineMatchingOrbits
