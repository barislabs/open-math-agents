import Mathlib

/-! Algebraic angular rigidity. The input is vanishing of each of the six
Laurent-frequency coefficients; analytic independence of unit-circle characters
is deliberately not asserted here. -/
namespace H2RotationRigidity

def coefficient {K : Type*} [Ring K] (a b c k : ℤ)
    (A B C D E F : K) : K :=
  (if k = a-b then A else 0) + (if k = b-c then B else 0) +
  (if k = c-a then C else 0) - (if k = b-a then D else 0) -
  (if k = c-b then E else 0) - (if k = a-c then F else 0)

/-- A six-frequency certificate forces all three rotation rates to agree.
The six difference hypotheses are precisely the possible two-rate collisions. -/
theorem rates_equal {K : Type*} [Ring K] (a b c : ℤ) (A B C D E F : K)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hD : D ≠ 0) (hE : E ≠ 0) (hF : F ≠ 0)
    (hCE : C-E ≠ 0) (hBF : B-F ≠ 0)
    (hAF : A-F ≠ 0) (hCD : C-D ≠ 0)
    (hBD : B-D ≠ 0) (hAE : A-E ≠ 0)
    (h : ∀ k, coefficient a b c k A B C D E F = 0) : a = b ∧ b = c := by
  -- One condition from each symmetric pair suffices for the six frequency tests.
  clear hA hB hF hBF hAF hBD
  have ab := h (a-b)
  have ac := h (a-c)
  have ba := h (b-a)
  have bc := h (b-c)
  have ca := h (c-a)
  have cb := h (c-b)
  simp only [coefficient] at ab ac ba bc ca cb
  grind

/-- Complex-point version of the Laurent coefficient certificate. Distinctness
and nonzero points supply all cancellation hypotheses. -/
theorem complex_rates_equal (a b c : ℤ) (P Q R : ℂ)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (h : ∀ k, coefficient a b c k
      (P * star Q) (Q * star R) (R * star P)
      (Q * star P) (R * star Q) (P * star R) = 0) :
    a = b ∧ b = c := by
  have hsP : star P ≠ 0 := by simpa using hP
  have hsQ : star Q ≠ 0 := by simpa using hQ
  have hsR : star R ≠ 0 := by simpa using hR
  have hsPQ : star P ≠ star Q := fun he => hPQ (star_injective he)
  have hsPR : star P ≠ star R := fun he => hPR (star_injective he)
  have hsQR : star Q ≠ star R := fun he => hQR (star_injective he)
  apply rates_equal a b c (P * star Q) (Q * star R) (R * star P)
    (Q * star P) (R * star Q) (P * star R)
  · exact mul_ne_zero hP hsQ
  · exact mul_ne_zero hQ hsR
  · exact mul_ne_zero hR hsP
  · exact mul_ne_zero hQ hsP
  · exact mul_ne_zero hR hsQ
  · exact mul_ne_zero hP hsR
  · simpa only [mul_sub] using mul_ne_zero hR (sub_ne_zero.mpr hsPQ)
  · simpa only [sub_mul] using mul_ne_zero (sub_ne_zero.mpr hPQ.symm) hsR
  · simpa only [mul_sub] using mul_ne_zero hP (sub_ne_zero.mpr hsQR)
  · simpa only [sub_mul] using mul_ne_zero (sub_ne_zero.mpr hQR.symm) hsP
  · simpa only [mul_sub] using mul_ne_zero hQ (sub_ne_zero.mpr hsPR.symm)
  · simpa only [sub_mul] using mul_ne_zero (sub_ne_zero.mpr hPR) hsQ
  · exact h

#print axioms rates_equal
#print axioms complex_rates_equal

end H2RotationRigidity



