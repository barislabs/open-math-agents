import H2RotationRigidity
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace H2RigidUnitMotion

open LaurentPolynomial
open scoped ComplexConjugate

noncomputable def motion (a b c : ℤ) (A B C D E F : ℂ) : LaurentPolynomial ℂ :=
  LaurentPolynomial.C A * T (a-b) + LaurentPolynomial.C B * T (b-c) +
  LaurentPolynomial.C C * T (c-a) - LaurentPolynomial.C D * T (b-a) -
  LaurentPolynomial.C E * T (c-b) - LaurentPolynomial.C F * T (a-c)

theorem unit_evaluation_injective (f : LaurentPolynomial ℂ)
    (zero : ∀ z : Circle, eval₂ (RingHom.id ℂ) (Circle.toUnits z) f=0) : f=0 := by
  obtain ⟨n,p,relation⟩ := exists_T_pow f
  have interval : Set.Infinite (Set.Ioc (-Real.pi) Real.pi) :=
    Set.Ioc_infinite (by linarith [Real.pi_pos])
  have injective : Set.InjOn (fun t : ℝ => (Circle.exp t:ℂ)) (Set.Ioc (-Real.pi) Real.pi) := by
    intro x hx y hy eq
    have args := congrArg Complex.arg eq
    rw [Circle.arg_exp hx.1 hx.2,Circle.arg_exp hy.1 hy.2] at args
    exact args
  have infinite := interval.image injective
  have polynomial_zero : p=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply infinite.mono
    rintro _ ⟨t,ht,rfl⟩
    have evaluated := congrArg (eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp t))) relation
    simp only [eval₂_toLaurent,map_mul,zero,mul_zero,zero_mul] at evaluated
    exact evaluated
  have product : f*T n=0 := by simpa [polynomial_zero] using relation.symm
  exact (mul_eq_zero.mp product).resolve_right (isUnit_T (n:ℤ)).ne_zero

theorem coefficients_zero (a b c : ℤ) (A B C D E F : ℂ)
    (zero : ∀ z : Circle,
      A*(z:ℂ)^(a-b)+B*(z:ℂ)^(b-c)+C*(z:ℂ)^(c-a)-
      D*(z:ℂ)^(b-a)-E*(z:ℂ)^(c-b)-F*(z:ℂ)^(a-c)=0) :
    ∀ k, H2RotationRigidity.coefficient a b c k A B C D E F=0 := by
  have eq : motion a b c A B C D E F=0 := by
    apply unit_evaluation_injective
    intro z
    simpa [motion,eval₂_C_mul_T] using zero z
  intro k
  have h:=congrArg (fun f : LaurentPolynomial ℂ => f.coeff k) eq
  simpa [motion,H2RotationRigidity.coefficient,← single_eq_C_mul_T,Finsupp.single_apply,eq_comm] using h

def signedDet (P Q R : ℂ) : ℂ :=
  P*star Q+Q*star R+R*star P-Q*star P-R*star Q-P*star R

theorem star_unit_power (z : Circle) (b : ℤ) :
    star ((z:ℂ)^b)=(z:ℂ)^(-b) := by
  simpa only [Circle.coe_zpow,Circle.coe_inv,zpow_neg,starRingEnd_apply] using (Circle.coe_inv_eq_conj (z^b)).symm

theorem product_unit_power (z : Circle) (P Q : ℂ) (a b : ℤ) :
    (P*(z:ℂ)^a)*star (Q*(z:ℂ)^b)=(P*star Q)*(z:ℂ)^(a-b) := by
  rw [star_mul,star_unit_power,sub_eq_add_neg,zpow_add₀ z.coe_ne_zero]
  ring

theorem rates_equal (a b c : ℤ) (P Q R : ℂ)
    (hP : P≠0) (hQ : Q≠0) (hR : R≠0)
    (hPQ : P≠Q) (hPR : P≠R) (hQR : Q≠R)
    (collinear : ∀ z : Circle,
      signedDet (P*(z:ℂ)^a) (Q*(z:ℂ)^b) (R*(z:ℂ)^c)=0) :
    a=b ∧ b=c := by
  apply H2RotationRigidity.complex_rates_equal a b c P Q R hP hQ hR hPQ hPR hQR
  apply coefficients_zero
  intro z
  have h:=collinear z
  simpa only [signedDet,product_unit_power] using h

theorem collinear_signedDet (P Q R : ℂ) (h : Collinear ℝ ({P,Q,R}:Set ℂ)) :
    signedDet P Q R=0 := by
  obtain ⟨o,v,on⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨p,hp⟩ := on P (by simp)
  obtain ⟨q,hq⟩ := on Q (by simp)
  obtain ⟨r,hr⟩ := on R (by simp)
  rw [hp,hq,hr]
  simp [signedDet,vadd_eq_add,Complex.real_smul]
  ring

theorem rates_equal_of_collinear (a b c : ℤ) (P Q R : ℂ)
    (hP : P≠0) (hQ : Q≠0) (hR : R≠0)
    (hPQ : P≠Q) (hPR : P≠R) (hQR : Q≠R)
    (collinear : ∀ z : Circle,
      Collinear ℝ ({P*(z:ℂ)^a,Q*(z:ℂ)^b,R*(z:ℂ)^c}:Set ℂ)) :
    a=b ∧ b=c :=
  rates_equal a b c P Q R hP hQ hR hPQ hPR hQR
    (fun z => collinear_signedDet _ _ _ (collinear z))

end H2RigidUnitMotion

#print axioms H2RigidUnitMotion.unit_evaluation_injective
#print axioms H2RigidUnitMotion.rates_equal
#print axioms H2RigidUnitMotion.rates_equal_of_collinear
