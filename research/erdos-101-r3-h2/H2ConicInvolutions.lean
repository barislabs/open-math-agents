import Mathlib

namespace H2ConicInvolutions

/-- The projective involution interchanges the two parameters on each
secant of the parabola through the point `(u,v)`, when `u^2 ≠ v`. -/
def involution {K : Type*} [CommRing K] (u v : K) : Matrix (Fin 2) (Fin 2) K :=
  !![u, -v; 1, -u]

def product {K : Type*} [CommRing K] (u v a b : K) : Matrix (Fin 2) (Fin 2) K :=
  involution u v * involution a b

def bracket {K : Type*} [CommRing K] (u v a b x y : K) : K :=
  (a-u)*(y-v) - (b-v)*(x-u)

/-- If `P` lies on the chord with parameters `x,y` and the chord is
nonvertical, its involution takes the parameter `x` to `y`. -/
theorem chord_action {K : Type*} [Field K] (u v x y : K)
    (h : v = u*(x+y) - x*y) (regular : x ≠ u) : (u*x - v)/(x-u) = y := by
  apply (div_eq_iff (sub_ne_zero.mpr regular)).mpr
  rw [h]
  ring

private theorem product_entries {K : Type*} [CommRing K] (u v a b : K) :
    product u v a b = !![u*a-v, v*a-u*b; a-u, u*a-b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [product, involution, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A product remembers the affine line on which both of its factors lie. -/
theorem carrier {K : Type*} [CommRing K] (u v a b x y : K) :
    (product u v a b 0 0 - product u v a b 1 1)*x -
      product u v a b 1 0*y + product u v a b 0 1 = -bracket u v a b x y := by
  rw [product_entries]
  simp [bracket]
  ring

theorem carrier_of_proportional {K : Type*} [CommRing K] (u v a b x y c d scale : K)
    (eq : product u v a b = scale • product x y c d) :
    bracket u v a b x y = 0 := by
  have h := carrier u v a b x y
  rw [eq] at h
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  have hz := carrier x y c d x y
  simp [bracket] at hz
  have cancel : -bracket u v a b x y = 0 := by linear_combination scale*hz - h
  exact neg_eq_zero.mp cancel

/-- The first point and the projective product determine the second point. -/
theorem second_unique {K : Type*} [Field K] (u v a b c d scale : K) (off : u^2 ≠ v)
    (eq : product u v a b = scale • product u v c d) : a = c ∧ b = d := by
  rw [product_entries, product_entries] at eq
  have h00 := congrArg (fun G : Matrix (Fin 2) (Fin 2) K => G 0 0) eq
  have h11 := congrArg (fun G : Matrix (Fin 2) (Fin 2) K => G 1 1) eq
  have h10 := congrArg (fun G : Matrix (Fin 2) (Fin 2) K => G 1 0) eq
  simp at h00 h11 h10
  have h : (1-scale)*(u^2-v) = 0 := by linear_combination h00 - u*h10
  have scale_one := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr off))
  rw [← scale_one, one_mul] at h10 h11
  have ac : a = c := by linear_combination h10
  exact ⟨ac, by rw [ac] at h11; linear_combination -h11⟩

/-- The commutator of two products with the same first point factors
as the collinearity determinant times the involution matrix. -/
theorem commutator {K : Type*} [CommRing K] (u v a b x y : K) :
    product u v a b * product u v x y - product u v x y * product u v a b =
      bracket u v a b x y • involution u v := by
  rw [product_entries, product_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [involution, bracket] <;> ring

theorem commute_iff {K : Type*} [CommRing K] (u v a b x y : K) :
    Commute (product u v a b) (product u v x y) ↔ bracket u v a b x y = 0 := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, commutator]
  constructor
  · intro eq
    simpa [involution] using congrArg (fun G : Matrix (Fin 2) (Fin 2) K => G 1 0) eq
  · intro h
    simp [h]

/-- The scale-invariant trace condition is quadratic in the second point. -/
theorem trace_equation {K : Type*} [CommRing K] (u v a b k : K) :
    (product u v a b).trace^2 - k*(product u v a b).det =
      (2*u*a - v - b)^2 - k*(v-u^2)*(b-a^2) := by
  rw [product_entries, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  ring

#print axioms chord_action
#print axioms carrier_of_proportional
#print axioms second_unique
#print axioms commute_iff
#print axioms trace_equation

end H2ConicInvolutions
