import Mathlib

noncomputable section
namespace H2QuarticDifferences
open Polynomial

/-- A nonzero displacement of a quartic has cubic fibres. -/
def differencePolynomial {F : Type*} [Field F] (h w : F) : F[X] :=
  C (4*h)*X^3+C (6*h^2)*X^2+C (4*h^3)*X+C (h^4-w)

theorem difference_eval {F : Type*} [Field F] (h w x : F) :
    (differencePolynomial h w).eval x=(x+h)^4-x^4-w := by
  simp only [differencePolynomial,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

theorem fibre_bound_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (four : (4:F)≠0) (h w : F) (nonzero : h≠0) :
    ((Finset.univ:Finset F).filter fun x => (x+h)^4-x^4=w).card≤3 := by
  classical
  let P := differencePolynomial h w
  have coeff : P.coeff 3=4*h := by
    simp only [P,differencePolynomial,coeff_add,coeff_C_mul_X_pow,
      coeff_C_mul_X,coeff_C]
    norm_num
  have pn : P≠0 := by
    intro eq
    have bad := congrArg (fun q : F[X] => q.coeff 3) eq
    rw [coeff] at bad
    simpa using (mul_ne_zero four nonzero) bad
  have degree : P.natDegree≤3 := by
    dsimp [P,differencePolynomial]
    compute_degree
  have roots : ((Finset.univ:Finset F).filter fun x => (x+h)^4-x^4=w).card
      ≤P.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    apply (Polynomial.mem_roots pn).mpr
    change P.eval x=0
    rw [show P.eval x=(x+h)^4-x^4-w from difference_eval h w x]
    exact sub_eq_zero.mpr (Finset.mem_filter.mp hx).2
  exact roots.trans degree

/-- Uniformly over primes p≥5, every displaced quartic difference has
at most three preimages. -/
theorem fibre_bound (p : ℕ) [Fact p.Prime] (large : 5≤p)
    (h w : ZMod p) (nonzero : h≠0) :
    ((Finset.univ:Finset (ZMod p)).filter fun x => (x+h)^4-x^4=w).card≤3 := by
  have four : (4:ZMod p)≠0 := by
    intro zero
    have divides : p∣4 := (ZMod.natCast_eq_zero_iff 4 p).mp zero
    have small := Nat.le_of_dvd (by decide : 0<4) divides
    omega
  exact fibre_bound_field four h w nonzero

/-- A generic direction-shell count with integer division. -/
theorem direction_shell_bound (L p Q : ℕ)
    (count : 6*L≤∑ q∈Finset.Icc 1 Q,4*q*3*(p/q)) :
    L≤2*p*Q := by
  have shell (q : ℕ) : 4*q*3*(p/q)≤12*p := calc
    _ = 12*((p/q)*q) := by ring
    _ ≤ 12*p := Nat.mul_le_mul_left 12 (Nat.div_mul_le_self p q)
  have total : (∑ q∈Finset.Icc 1 Q,4*q*3*(p/q))≤12*p*Q := calc
    _ ≤ ∑ _q∈Finset.Icc 1 Q,12*p := Finset.sum_le_sum fun q _ => shell q
    _ = _ := by simp [Nat.card_Icc]; ring
  have bound : 6*L≤6*(2*p*Q) := by
    calc
      _ ≤ _ := count.trans total
      _ = _ := by ring
  omega

end H2QuarticDifferences
#print axioms H2QuarticDifferences.fibre_bound
#print axioms H2QuarticDifferences.direction_shell_bound
