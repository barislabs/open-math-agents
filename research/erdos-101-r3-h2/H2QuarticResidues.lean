import Mathlib

namespace H2QuarticResidues



def e2 {K : Type*} [CommRing K] (a b c d : K) := a*b+a*c+a*d+b*c+b*d+c*d

def e3 {K : Type*} [CommRing K] (a b c d : K) := a*b*c+a*b*d+a*c*d+b*c*d

def dispersion {K : Type*} [CommRing K] (a b c d : K) :=
  (a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2

theorem dispersion_three_squares {K : Type*} [CommRing K] (i j m : K) :
    dispersion 0 i j m = (i+j-m)^2+(i-j+m)^2+(-i+j+m)^2 := by
  unfold dispersion
  ring

section Field
variable {K : Type*} [Field K]

private theorem secant (a b s t : K) (hab : a ≠ b)
    (ha : a^4=s*a+t) (hb : b^4=s*b+t) :
    a^3+a^2*b+a*b^2+b^3=s := by
  have h : (a-b)*(a^3+a^2*b+a*b^2+b^3-s)=0 := by
    linear_combination ha-hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))

private theorem triple_secant (a b c s t : K) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a^4=s*a+t) (hb : b^4=s*b+t)
    (hc : c^4=s*c+t) : a^2+a*(b+c)+b^2+b*c+c^2=0 := by
  have h1 := secant a b s t hab ha hb
  have h2 := secant a c s t hac ha hc
  have h : (b-c)*(a^2+a*(b+c)+b^2+b*c+c^2)=0 := by
    linear_combination h1-h2
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hbc)

theorem elementary_sums (a b c d s t : K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a^4=s*a+t) (hb : b^4=s*b+t)
    (hc : c^4=s*c+t) (hd : d^4=s*d+t) :
    a+b+c+d=0 ∧ e2 a b c d=0 := by
  have h1 := triple_secant a b c s t hab hac hbc ha hb hc
  have h2 := triple_secant a b d s t hab had hbd ha hb hd
  have h : (c-d)*(a+b+c+d)=0 := by linear_combination h1-h2
  have hs := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hcd)
  refine ⟨hs, ?_⟩
  unfold e2
  linear_combination (a+b+c)*hs-h1

theorem dispersion_zero (a b c d s t : K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a^4=s*a+t) (hb : b^4=s*b+t)
    (hc : c^4=s*c+t) (hd : d^4=s*d+t) : dispersion a b c d=0 := by
  obtain ⟨h1,h2⟩ := elementary_sums a b c d s t hab hac had hbc hbd hcd ha hb hc hd
  unfold dispersion e2 at *
  linear_combination 3*(a+b+c+d)*h1-8*h2

/-- The third elementary symmetric sum equals the slope of the line. -/
theorem slope_eq_e3 (a b c d s t : K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a^4=s*a+t) (hb : b^4=s*b+t)
    (hc : c^4=s*c+t) (hd : d^4=s*d+t) : e3 a b c d = s := by
  obtain ⟨hs, h₂⟩ := elementary_sums a b c d s t hab hac had hbc hbd hcd ha hb hc hd
  have h := secant a b s t hab ha hb
  unfold e2 at h₂
  unfold e3
  linear_combination (a+b)*h₂ + (a*b-(a+b)^2)*hs + h

/-- The signed direction constraint in the centred offset variables. -/
theorem offset_direction (x u i j m s : K) (four : (4 : K) ≠ 0)
    (sum_zero : x + (x+u*i) + (x+u*j) + (x+u*m) = 0)
    (slope : e3 x (x+u*i) (x+u*j) (x+u*m) = s) :
    8*(u*s) = -u^4*(i+j-m)*(i-j+m)*(-i+j+m) := by
  have hx : x = -u*(i+j+m)/4 := (eq_div_iff four).mpr (by linear_combination sum_zero)
  rw [← slope, hx]
  unfold e3
  field_simp [four]
  ring

end Field

 theorem affine_dispersion {K : Type*} [CommRing K] (t u a b c d : K) :
    dispersion (t+u*a) (t+u*b) (t+u*c) (t+u*d)=u^2*dispersion a b c d := by
  unfold dispersion
  ring

theorem integer_dispersion_bounds (i j m : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (him : i ≤ m) (hjm : j ≤ m) (hm : 0 < m) :
    0 < dispersion 0 i j m ∧ dispersion 0 i j m ≤ 4*m^2 := by
  unfold dispersion
  constructor
  · nlinarith [sq_nonneg (i-j), sq_nonneg (i-m), sq_nonneg (j-m),
      sq_nonneg i, sq_nonneg j, sq_pos_of_pos hm]
  · nlinarith [mul_nonneg hi (sub_nonneg.mpr him),
      mul_nonneg hj (sub_nonneg.mpr hjm), sq_nonneg (i+j-m)]

theorem dispersion_dvd (p : ℕ) (i j m : ℤ)
    (h : dispersion (0 : ZMod p) (i : ZMod p) (j : ZMod p) (m : ZMod p)=0) :
    (p : ℤ) ∣ dispersion 0 i j m := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa only [dispersion, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_zero] using h

theorem affine_dispersion_zero {K : Type*} [Field K] (t u a b c d : K)
    (hu : u ≠ 0)
    (h : dispersion (t+u*a) (t+u*b) (t+u*c) (t+u*d)=0) :
    dispersion a b c d=0 := by
  rw [affine_dispersion] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hu)

theorem prime_bound (p : ℕ) (i j m : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (him : i ≤ m) (hjm : j ≤ m) (hm : 0 < m)
    (h : dispersion (0 : ZMod p) (i : ZMod p) (j : ZMod p) (m : ZMod p)=0) :
    (p : ℤ) ≤ 4*m^2 := by
  obtain ⟨hpos, hupper⟩ := integer_dispersion_bounds i j m hi hj him hjm hm
  exact le_trans (Int.le_of_dvd hpos (dispersion_dvd p i j m h)) hupper

/-- End-to-end modular transfer. Distinctness refers to the actual translated
    field values; no ordering or primality assumptions are hidden here. -/
theorem quartic_progression_dvd (p : ℕ) [Fact p.Prime] (i j m : ℤ)
    (t u s v : ZMod p) (hu : u ≠ 0)
    (hab : t+u*0 ≠ t+u*(i : ZMod p))
    (hac : t+u*0 ≠ t+u*(j : ZMod p))
    (had : t+u*0 ≠ t+u*(m : ZMod p))
    (hbc : t+u*(i : ZMod p) ≠ t+u*(j : ZMod p))
    (hbd : t+u*(i : ZMod p) ≠ t+u*(m : ZMod p))
    (hcd : t+u*(j : ZMod p) ≠ t+u*(m : ZMod p))
    (ha : (t+u*0)^4=s*(t+u*0)+v)
    (hb : (t+u*(i : ZMod p))^4=s*(t+u*(i : ZMod p))+v)
    (hc : (t+u*(j : ZMod p))^4=s*(t+u*(j : ZMod p))+v)
    (hd : (t+u*(m : ZMod p))^4=s*(t+u*(m : ZMod p))+v) :
    (p : ℤ) ∣ dispersion 0 i j m := by
  apply dispersion_dvd
  apply affine_dispersion_zero t u 0 (i : ZMod p) (j : ZMod p) (m : ZMod p) hu
  exact dispersion_zero _ _ _ _ s v hab hac had hbc hbd hcd ha hb hc hd

#print axioms prime_bound
#print axioms quartic_progression_dvd
#print axioms integer_dispersion_bounds
#print axioms dispersion_dvd
#print axioms affine_dispersion_zero
#print axioms elementary_sums
#print axioms slope_eq_e3
#print axioms offset_direction
#print axioms dispersion_zero
#print axioms dispersion_three_squares
#print axioms affine_dispersion
end H2QuarticResidues
