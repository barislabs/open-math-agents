import Mathlib

/-! Local torsion and distinctness for extracting common steps from a
proper coset progression in an arbitrary abelian group. -/

open scoped BigOperators

namespace H2ProgressionTorsion

variable {G : Type*} [AddCommGroup G]

theorem short_torsion_in_subgroup {ι : Type*} [Fintype ι]
    (H : AddSubgroup G) (L : ι → ℤ) (g : ι → G)
    (proper : ∀ a b : ι → ℤ, (∀ i, 0 ≤ a i ∧ a i < L i) →
      (∀ i, 0 ≤ b i ∧ b i < L i) →
      (∑ i, a i • g i) - (∑ i, b i • g i) ∈ H → a = b)
    (e : ℕ) (positive : 0 < e) (h : G) (inH : h ∈ H) (d : ι → ℤ)
    (short : ∀ i, |(e : ℤ)*d i| < L i) (torsion : e • (h + ∑ i, d i • g i) = 0) :
    d = 0 ∧ e • h = 0 := by
  let c (i : ι) := (e : ℤ)*d i
  let a (i : ι) := max (c i) 0
  let b (i : ι) := max (-c i) 0
  have scale : e • (∑ i, d i • g i) = ∑ i, c i • g i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← natCast_zsmul, smul_smul]
  rw [nsmul_add, scale] at torsion
  have split : (∑ i, a i • g i) - (∑ i, b i • g i) = ∑ i, c i • g i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    congr 1
    dsimp [a, b]
    omega
  have inBox (i : ι) : 0 ≤ a i ∧ a i < L i ∧ 0 ≤ b i ∧ b i < L i := by
    obtain ⟨low, high⟩ := abs_lt.mp (short i)
    change -L i < c i at low
    change c i < L i at high
    dsimp [a, b]
    omega
  have member : (∑ i, a i • g i) - (∑ i, b i • g i) ∈ H := by
    rw [split, show (∑ i, c i • g i) = -(e • h) by
      calc
        _ = (e • h + ∑ i, c i • g i) - e • h := by abel
        _ = _ := by rw [torsion, zero_sub]]
    exact H.neg_mem (H.nsmul_mem inH e)
  have agree := proper a b (fun i => ⟨(inBox i).1, (inBox i).2.1⟩)
    (fun i => (inBox i).2.2) member
  have zero : d = 0 := by
    funext i
    have eq := congrFun agree i
    change max (c i) 0 = max (-c i) 0 at eq
    have vanish : c i = 0 := by omega
    exact (mul_eq_zero.mp vanish).resolve_left (by exact_mod_cast positive.ne')
  refine ⟨zero, ?_⟩
  simp only [c, zero, Pi.zero_apply, mul_zero, zero_zsmul, Finset.sum_const_zero, add_zero] at torsion
  exact torsion

theorem factorial_avoidance {u : G} {L j : ℕ} (outside : L.factorial • u ≠ 0)
    (positive : 0 < j) (short : j ≤ L) : j • u ≠ 0 := by
  intro zero
  obtain ⟨d, hd⟩ := Nat.dvd_factorial positive short
  apply outside
  rw [hd, mul_nsmul, zero, nsmul_zero]

/-- Taking the common integer step cannot identify any of the eleven
labels when the original direction avoids the bounded-order subgroup. -/
theorem injective_eleven_after_step {u : G} {M m : ℕ}
    (outside : (10*M).factorial • u ≠ 0) (positive : 0 < m) (bounded : m ≤ M) :
    Function.Injective fun i : Fin 11 => i.val • (m • u) := by
  have impossible {i j : Fin 11} (lt : i.val < j.val)
      (eq : i.val • (m • u) = j.val • (m • u)) : False := by
    let k := j.val-i.val
    have kpos : 0 < k := Nat.sub_pos_of_lt lt
    have kmax : k ≤ 10 := by have := j.isLt; dsimp [k]; omega
    have zero : k • (m • u) = 0 := by
      apply add_right_cancel (b := i.val • (m • u))
      rw [zero_add, ← add_nsmul, show k+i.val = j.val from Nat.sub_add_cancel lt.le, ← eq]
    have small := Nat.mul_le_mul kmax bounded
    have pos := Nat.mul_pos kpos positive
    exact factorial_avoidance outside pos small (by rwa [Nat.mul_comm k m, mul_nsmul])
  intro i j equal
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · exact (impossible lt equal).elim
  · exact eq
  · exact (impossible gt equal.symm).elim

theorem equal_image_directions {J : Type*} [AddCommGroup J] (f g : G →+ J)
    {x y x' y' : G} (same : f x + g y = f x' + g y') : f (x'-x) = g (y-y') := by
  rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using same.symm

/-- Independently choosing one value for each wildcard block of a
combinatorial subspace gives an injective coordinate map. -/
theorem disjoint_wildcard_blocks_injective {ι κ A : Type*} [Fintype ι] [DecidableEq κ]
    [AddCommMonoid A] (W : ι → Finset κ) (nonempty : ∀ i, (W i).Nonempty)
    (disjoint : ∀ i j, i ≠ j → Disjoint (W i) (W j)) :
    Function.Injective fun v : ι → A => fun k : κ => ∑ i, if k ∈ W i then v i else 0 := by
  classical
  intro v w eq
  funext i
  obtain ⟨k, hk⟩ := nonempty i
  have eval (a : ι → A) : (∑ j, if k ∈ W j then a j else 0) = a i := by
    rw [Finset.sum_eq_single i]
    · simp [hk]
    · intro j _ ne
      have out : k ∉ W j := fun inside => Finset.disjoint_left.mp (disjoint j i ne) inside hk
      simp [out]
    · simp
  rw [← eval v, ← eval w]
  exact congrFun eq k

def removed1009 : Finset ℤ := {171, 291, 360, 407, 473, 530, 667, 914, 990}

private theorem avoids_removed1009 {z : ℤ} (low : -87 ≤ z) (high : z ≤ 87) (hne : z ≠ -19) :
    z % 1009 ∉ removed1009 := by
  have residue : z % 1009 = z ∨ z % 1009 = z+1009 := by omega
  rcases residue with eq | eq <;> rw [eq] <;> simp [removed1009] <;> omega

/-- All records of the smaller cubic patch are present in the explicit
1009-element arithmetic table after its nine deletions in each role. -/
theorem example_patch1009 (i j d : ℤ)
    (hi : -4 ≤ i ∧ i ≤ 5) (hj : -3 ≤ j ∧ j ≤ 3) (hd : -2 ≤ d ∧ d ≤ 2)
    (hsum : -3 ≤ i+j ∧ i+j ≤ 3) :
    i % 1009 ∉ removed1009 ∧
      (j+12*d) % 1009 ∉ removed1009 ∧
      (i+j+12*d) % 1009 ∉ removed1009 ∧
      (12*(i+d)+j) % 1009 ∉ removed1009 := by
  refine ⟨avoids_removed1009 ?_ ?_ ?_, avoids_removed1009 ?_ ?_ ?_,
    avoids_removed1009 ?_ ?_ ?_, avoids_removed1009 ?_ ?_ ?_⟩ <;> omega

#print axioms short_torsion_in_subgroup
#print axioms injective_eleven_after_step
#print axioms equal_image_directions
#print axioms disjoint_wildcard_blocks_injective
#print axioms example_patch1009

end H2ProgressionTorsion
