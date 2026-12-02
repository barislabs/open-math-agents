import Mathlib

/-! The smooth affine part of a cuspidal cubic can be written as (s,s³).
The polynomial below says that the outside point (u,v) lies on the chord
labelled by s,t. We rule out a full affine line of labels in its zero set.
This also verifies the calculation over the complex numbers. -/

namespace H2CuspidalPencil

def pencil (u v s t : ℂ) : ℂ :=
  s * t * (s + t) - u * (s ^ 2 + s * t + t ^ 2) + v

theorem chord_equation (u v s t : ℂ) :
    (t - s) * pencil u v s t =
      (t - s) * (v - s ^ 3) - (t ^ 3 - s ^ 3) * (u - s) := by
  unfold pencil
  ring

/-- If the pencil correspondence contains a nonconstant affine line of
labels, the supposed outside point itself belongs to the cuspidal cubic. -/
theorem line_forces_cubic (u v s t a b : ℂ) (moves : a ≠ 0 ∨ b ≠ 0)
    (onLine : ∀ r : ℂ, pencil u v (s + r*a) (t + r*b) = 0) :
    v = u ^ 3 := by
  have atZero := onLine 0
  have atOne := onLine 1
  have atNegOne := onLine (-1)
  have atTwo := onLine 2
  unfold pencil at atZero atOne atNegOne atTwo
  simp only [zero_mul, add_zero] at atZero
  have cubic : a * b * (a + b) = 0 := by
    linear_combination (atTwo - 3*atOne + 3*atZero - atNegOne) / 6
  have quadratic :
      (s*b + t*a)*(a+b) + a*b*(s+t) - u*(a^2+a*b+b^2) = 0 := by
    linear_combination (atOne + atNegOne - 2*atZero) / 2
  rcases mul_eq_zero.mp cubic with hprod | hsum
  · rcases mul_eq_zero.mp hprod with ha | hb
    · subst a
      have bne : b ≠ 0 := moves.resolve_left (by simp)
      have eq : (s-u)*b^2 = 0 := by linear_combination quadratic
      have same : s = u := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ bne))
      rw [same] at atZero
      linear_combination atZero
    · subst b
      have ane : a ≠ 0 := moves.resolve_right (by simp)
      have eq : (t-u)*a^2 = 0 := by linear_combination quadratic
      have same : t = u := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ ane))
      rw [same] at atZero
      linear_combination atZero
  · have hb : b = -a := by linear_combination hsum
    subst b
    have ane : a ≠ 0 := fun h => by simp [h] at moves
    have eq : (s+t+u)*a^2 = 0 := by linear_combination -quadratic
    have same : s+t+u = 0 := (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ ane)
    have ht : t = -s-u := by linear_combination same
    rw [ht] at atZero
    linear_combination atZero

end H2CuspidalPencil

#print axioms H2CuspidalPencil.chord_equation
#print axioms H2CuspidalPencil.line_forces_cubic
