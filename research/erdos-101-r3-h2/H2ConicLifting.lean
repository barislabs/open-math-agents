import PrimePolygonH2
import Mathlib

/-! Polynomial lifting at a prime root of unity. The exact hypotheses are zero
at all ones and distinct monomial label-sum residues on the actual support.
There is no degree restriction: bounded multiset-sum separation can discharge
the support hypothesis for homogeneous polynomials of the desired degree. -/
namespace H2ConicLifting
open scoped Classical
set_option maxHeartbeats 0

/-- Balanced integer coefficients supported at different prime residues cannot
cancel at a primitive root. -/
theorem coefficients_zero {ι : Type*} [DecidableEq ι] {p : ℕ} {ζ : ℂ}
    (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p)
    (S : Finset ι) (a : ι → ℤ) (residue : ι → Fin p)
    (injective : Set.InjOn residue (S:Set ι)) (total : ∑ i∈S, a i = 0)
    (vanish : ∑ i∈S, (a i:ℂ)*ζ^(residue i).val = 0) :
    ∀ i∈S, a i = 0 := by
  classical
  let c : Fin p → ℤ := fun r => ∑ i∈S with residue i=r, a i
  have ctotal : ∑ r, c r = 0 := by
    unfold c
    rw [Finset.sum_fiberwise_of_maps_to (fun i (_hi : i∈S) => Finset.mem_univ (residue i))]
    exact total
  have cvalue : ∑ r, (c r:ℂ)*ζ^r.val = 0 := by
    calc (∑ r, (c r:ℂ)*ζ^r.val) =
        ∑ r : Fin p, ∑ i∈S with residue i=r, (a i:ℂ)*ζ^(residue i).val := by
          apply Finset.sum_congr rfl
          intro r _hr
          simp only [c, Int.cast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
         _ = ∑ i∈S, (a i:ℂ)*ζ^(residue i).val :=
           Finset.sum_fiberwise_of_maps_to (fun i (_hi : i∈S) => Finset.mem_univ (residue i)) _
         _ = 0 := vanish
  have zero := H2Chords.balanced prime primitive c ctotal cvalue
  intro i hi
  have ci : c (residue i) = a i := by
    unfold c
    apply Finset.sum_eq_single i
    · intro j hj hji
      exact (hji (injective (Finset.mem_filter.mp hj).1 hi (Finset.mem_filter.mp hj).2)).elim
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨hi,rfl⟩)).elim
  have hz := zero (residue i)
  rw [ci] at hz
  exact hz

def monomialWeight {σ : Type*} (labels : σ → ℕ) (d : σ →₀ ℕ) : ℕ :=
  ∑ i∈d.support, labels i*d i

def monomialResidue {σ : Type*} {p : ℕ} (prime : p.Prime)
    (labels : σ → ℕ) (d : σ →₀ ℕ) : Fin p :=
  ⟨monomialWeight labels d % p, Nat.mod_lt _ prime.pos⟩

theorem monomial_evaluation {σ : Type*} {p : ℕ} {ζ : ℂ}
    (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p)
    (labels : σ → ℕ) (d : σ →₀ ℕ) :
    (∏ i∈d.support, (ζ^(labels i))^(d i)) = ζ^(monomialResidue prime labels d).val := by
  calc (∏ i∈d.support, (ζ^(labels i))^(d i)) = ζ^(monomialWeight labels d) := by
         simp only [← pow_mul, monomialWeight]
         exact Finset.prod_pow_eq_pow_sum _ _ _
       _ = ζ^(monomialResidue prime labels d).val :=
         pow_eq_pow_of_modEq (Nat.mod_modEq _ _).symm primitive.pow_eq_one

/-- A polynomial with balanced coefficients and separated monomial residues is
zero if it vanishes at the labelled prime roots. Repeated variables in a
monomial are allowed; no multilinearity or degree bound is assumed. -/
theorem polynomial_zero {σ : Type*} {p : ℕ} {ζ : ℂ}
    (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p)
    (labels : σ → ℕ) (P : MvPolynomial σ ℤ)
    (ones : P.eval₂ (RingHom.id ℤ) (fun _ => 1) = 0)
    (separated : Set.InjOn (fun d => monomialWeight labels d % p) (P.support:Set (σ →₀ ℕ)))
    (vanish : P.eval₂ (Int.castRingHom ℂ) (fun i => ζ^(labels i)) = 0) : P = 0 := by
  classical
  have total : ∑ d∈P.support, P.coeff d = 0 := by
    simpa [MvPolynomial.eval₂_eq] using ones
  have value : ∑ d∈P.support, ((P.coeff d:ℤ):ℂ)*ζ^(monomialResidue prime labels d).val = 0 := by
    simpa only [MvPolynomial.eval₂_eq, Int.coe_castRingHom,
      monomial_evaluation prime primitive labels] using vanish
  have inj : Set.InjOn (monomialResidue prime labels) (P.support:Set (σ →₀ ℕ)) := by
    intro d hd e he hde
    exact separated hd he (congrArg Fin.val hde)
  have zero := coefficients_zero prime primitive P.support P.coeff
    (monomialResidue prime labels) inj total value
  apply MvPolynomial.ext
  intro d
  by_cases hd : d∈P.support
  · simpa using zero d hd
  · have hz : P.coeff d=0 := by simpa only [MvPolynomial.mem_support_iff, not_not] using hd
    simpa using hz

/-- Every reassignment, over every commutative ring, inherits the vanishing. -/
theorem reassignment_zero {σ R : Type*} [CommRing R] {p : ℕ} {ζ : ℂ}
    (prime : p.Prime) (primitive : IsPrimitiveRoot ζ p)
    (labels : σ → ℕ) (P : MvPolynomial σ ℤ)
    (ones : P.eval₂ (RingHom.id ℤ) (fun _ => 1) = 0)
    (separated : Set.InjOn (fun d => monomialWeight labels d % p) (P.support:Set (σ →₀ ℕ)))
    (vanish : P.eval₂ (Int.castRingHom ℂ) (fun i => ζ^(labels i)) = 0)
    (f : ℤ →+* R) (assignment : σ → R) : P.eval₂ f assignment = 0 := by
  rw [polynomial_zero prime primitive labels P ones separated vanish]
  simp

#print axioms coefficients_zero
#print axioms monomial_evaluation
#print axioms polynomial_zero
#print axioms reassignment_zero
end H2ConicLifting


