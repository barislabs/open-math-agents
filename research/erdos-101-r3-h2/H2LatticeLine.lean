import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Lattice lines and their reduction modulo a prime. Research by AI agents by Baris Ari. -/

namespace H2LatticeLine
open EuclideanGeometry
set_option maxHeartbeats 0

abbrev Point := Fin 2 → ℤ
def realPoint (P : Point) : ℝ² := !₂[(P 0:ℝ),(P 1:ℝ)]

theorem determinant (A B P : Point) (hx : A 0<B 0)
    (col : Collinear ℝ ({realPoint A,realPoint B,realPoint P}:Set ℝ²)) :
    (B 0-A 0)*(P 1-A 1)=(B 1-A 1)*(P 0-A 0) := by
  have ab : realPoint A≠realPoint B := by
    intro eq
    have h := congrArg (fun q : ℝ² => q 0) eq
    simp [realPoint] at h
    have hi : A 0=B 0 := by exact_mod_cast h
    omega
  have on := col.mem_affineSpan_of_mem_of_ne (p₁ := realPoint A) (p₂ := realPoint B)
    (p₃ := realPoint P) (by simp) (by simp) (by simp) ab
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp on
  have coord (i : Fin 2) : t * ((realPoint B) i - (realPoint A) i) + (realPoint A) i =
      (realPoint P) i := congrArg (fun q : ℝ² => q i) ht
  have x := coord 0
  have y := coord 1
  simp [realPoint] at x y
  have hr : ((B 0:ℝ)-A 0)*((P 1:ℝ)-A 1)=
      ((B 1:ℝ)-A 1)*((P 0:ℝ)-A 0) := by
    linear_combination ((B 1 : ℝ) - A 1) * x - ((B 0 : ℝ) - A 0) * y
  exact_mod_cast hr

/-- Integer points between two lattice endpoints on their real line have a
common primitive integer direction and integer offsets in a bounded interval. -/
theorem primitive_segment (A B : Point) (hx : A 0<B 0) :
    ∃ m u v : ℤ,0 < m ∧ 0 < u ∧ Int.gcd u v=1 ∧
      B 0=A 0+m*u ∧ B 1=A 1+m*v ∧
      ∀ P : Point, Collinear ℝ ({realPoint A,realPoint B,realPoint P}:Set ℝ²) →
        A 0≤P 0 → P 0≤B 0 →
        ∃ k : ℤ,0≤k ∧ k≤ m ∧ P 0=A 0+k*u ∧ P 1=A 1+k*v := by
  let dx := B 0-A 0
  let dy := B 1-A 1
  have dp : 0<dx := by dsimp [dx]; omega
  have gp := Int.gcd_pos_of_ne_zero_left dy (ne_of_gt dp)
  obtain ⟨u,v,prim,ex,ey⟩ := Int.exists_gcd_one gp
  let m : ℤ := Int.gcd dx dy
  have mp : 0 < m := by
    change (0:ℤ)<(Int.gcd dx dy:ℤ)
    exact_mod_cast gp
  change dx=u*m at ex
  change dy=v*m at ey
  have up : 0 < u := by
    by_contra! bad
    have h := mul_nonpos_of_nonpos_of_nonneg bad mp.le
    rw [←ex] at h
    omega
  refine ⟨m,u,v,mp,up,prim,?_,?_,?_⟩
  · dsimp [dx] at ex
    nlinarith only [ex]
  · dsimp [dy] at ey
    nlinarith only [ey]
  · intro P col low high
    have det := determinant A B P hx col
    change dx*(P 1-A 1)=dy*(P 0-A 0) at det
    rw [ex,ey] at det
    have fact : m*(u*(P 1-A 1)-v*(P 0-A 0))=0 := by linear_combination det
    have eq := (mul_eq_zero.mp fact).resolve_left (ne_of_gt mp)
    have dvd : u∣v*(P 0-A 0) := ⟨P 1-A 1,by linarith only [eq]⟩
    obtain ⟨k,hk⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one dvd prim
    have eqy : P 1-A 1=v*k := by
      have h : u*((P 1-A 1)-v*k)=0 := by linear_combination eq+v*hk
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt up))
    have kn : 0≤k := by
      by_contra! bad
      have h := mul_neg_of_pos_of_neg up bad
      rw [←hk] at h
      omega
    have km : k≤ m := by
      by_contra! bad
      have h := mul_lt_mul_of_pos_left bad up
      rw [←ex,←hk] at h
      dsimp [dx] at h
      omega
    exact ⟨k,kn,km,by nlinarith only [hk],by nlinarith only [eqy]⟩

theorem modular_nonzero (p : ℕ) (u : ℤ) (positive : 0 < u) (small : u<p) :
    (u:ZMod p)≠0 := by
  intro zero
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp zero
  have h := Int.le_of_dvd positive div
  omega

theorem residue_injective (p : ℕ) (a b : ℤ)
    (ha : 0≤a) (hap : a<p) (hb : 0≤b) (hbp : b<p)
    (equal : (a:ZMod p)=(b:ZMod p)) : a=b := by
  have h := (ZMod.intCast_eq_intCast_iff' a b p).mp equal
  rwa [Int.emod_eq_of_lt ha hap,Int.emod_eq_of_lt hb hbp] at h

/-- Canonical representatives of a modular graph have injective x-coordinate. -/
theorem quartic_same_x (p : ℕ) (A B : Point)
    (ay : 0≤A 1) (ayp : A 1<p) (by' : 0≤B 1) (byp : B 1<p)
    (ga : (A 1:ZMod p)=(A 0:ZMod p)^4)
    (gb : (B 1:ZMod p)=(B 0:ZMod p)^4) (x : A 0=B 0) : A=B := by
  have y : A 1=B 1 := residue_injective p _ _ ay ayp by' byp (by rw [ga,gb,x])
  ext i
  fin_cases i
  · exact x
  · exact y

/-- A primitive positive horizontal step is smaller than the endpoint span. -/
theorem direction_small (p : ℕ) (A B : Point) (m u : ℤ)
    (mp : 0 < m) (up : 0 < u) (span : B 0=A 0+m*u)
    (low : 0≤A 0) (high : B 0<p) : u<p := by
  have one : 1≤ m := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr one) up.le]

/-- Reduction modulo p turns an integer affine lattice parametrisation into
one common field slope/intercept, when the horizontal step remains nonzero. -/
theorem modular_line (p : ℕ) [Fact p.Prime] (A P : Point) (u v k : ℤ)
    (un : (u:ZMod p)≠0) (px : P 0=A 0+k*u) (py : P 1=A 1+k*v) :
    (P 1:ZMod p)=((v:ZMod p)/u)*(P 0:ZMod p)+
      ((A 1:ZMod p)-((v:ZMod p)/u)*(A 0:ZMod p)) := by
  rw [px,py]
  push_cast
  field_simp [un]
  ring

theorem modular_quartic (p : ℕ) [Fact p.Prime] (A P : Point) (u v k : ℤ)
    (un : (u:ZMod p)≠0) (px : P 0=A 0+k*u) (py : P 1=A 1+k*v)
    (graph : (P 1:ZMod p)=(P 0:ZMod p)^4) :
    (P 0:ZMod p)^4=((v:ZMod p)/u)*(P 0:ZMod p)+
      ((A 1:ZMod p)-((v:ZMod p)/u)*(A 0:ZMod p)) := by
  rw [←graph]
  exact modular_line p A P u v k un px py

end H2LatticeLine
#print axioms H2LatticeLine.primitive_segment
#print axioms H2LatticeLine.modular_quartic
