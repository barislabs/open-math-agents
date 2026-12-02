import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The exact four-ary witness-tree exponent induction.
This file verifies every leaf-prescription pattern. The geometric embedding counts
and Bernoulli probability space are additional inputs. Research by AI agents by Baris Ari. -/
namespace H2WitnessTreeBounds

structure Stats where
  leaves : ℕ
  fixedDeficit : ℚ
  freeDeficit : ℚ

def pairDeficit (x y : Stats) : ℚ :=
  max (max (x.freeDeficit+y.fixedDeficit) (x.fixedDeficit+y.freeDeficit))
    (x.freeDeficit+y.freeDeficit-1)

def combine (x : Fin 4 → Stats) : Stats :=
  let d := pairDeficit (x 0) (x 1)
  let e := pairDeficit (x 2) (x 3)
  ⟨(x 0).leaves+(x 1).leaves+(x 2).leaves+(x 3).leaves,
    d+e, max (d+e) (max ((x 0).freeDeficit+(x 1).freeDeficit+e)
      ((x 2).freeDeficit+(x 3).freeDeficit+d))⟩

def s (t : ℕ) : ℚ := 2/3-2/(3*4^t)
def r (t : ℕ) : ℚ := 2/3+1/(3*4^t)

theorem slope_step (t : ℕ) :
    s (t+1)=(s t+r t)/2 ∧ r (t+1)=(r t+s (t+1))/2 := by
  have h : (4:ℚ)^t≠0 := by positivity
  constructor <;> dsimp [s,r] <;> rw [pow_succ] <;> field_simp <;> ring

theorem pair_bound (x y : Stats) (a b : ℚ)
    (xa : a*x.leaves≤x.fixedDeficit) (xb : b*x.leaves≤x.freeDeficit)
    (ya : a*y.leaves≤y.fixedDeficit) (yb : b*y.leaves≤y.freeDeficit) :
    ((a+b)/2)*(x.leaves+y.leaves)≤pairDeficit x y := by
  have h1 : x.freeDeficit+y.fixedDeficit≤pairDeficit x y :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h2 : x.fixedDeficit+y.freeDeficit≤pairDeficit x y :=
    (le_max_right _ _).trans (le_max_left _ _)
  linarith

theorem combine_bound (t : ℕ) (x : Fin 4 → Stats)
    (ha : ∀ i,s t*(x i).leaves≤(x i).fixedDeficit)
    (hb : ∀ i,r t*(x i).leaves≤(x i).freeDeficit) :
    s (t+1)*(combine x).leaves≤(combine x).fixedDeficit ∧
    r (t+1)*(combine x).leaves≤(combine x).freeDeficit := by
  have d := pair_bound (x 0) (x 1) (s t) (r t) (ha 0) (hb 0) (ha 1) (hb 1)
  have e := pair_bound (x 2) (x 3) (s t) (r t) (ha 2) (hb 2) (ha 3) (hb 3)
  rw [←(slope_step t).1] at d e
  have h1 : (x 0).freeDeficit+(x 1).freeDeficit+pairDeficit (x 2) (x 3)≤
      (combine x).freeDeficit := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : (x 2).freeDeficit+(x 3).freeDeficit+pairDeficit (x 0) (x 1)≤
      (combine x).freeDeficit := (le_max_right _ _).trans (le_max_right _ _)
  have hs := (slope_step t).2
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have hb3 := hb 3
  constructor
  · dsimp [combine]
    push_cast
    nlinarith only [d,e]
  · have casts : ((combine x).leaves:ℚ)=
        (x 0).leaves+(x 1).leaves+(x 2).leaves+(x 3).leaves := by
      simp [combine]
    rw [casts,hs]
    nlinarith only [d,e,h1,h2,hb0,hb1,hb2,hb3]

inductive Pattern : ℕ → Type
  | leaf (prescribed : Bool) : Pattern 0
  | branch {t : ℕ} (children : Fin 4 → Pattern t) : Pattern (t+1)

def stats : {t : ℕ} → Pattern t → Stats
  | _,.leaf false => ⟨0,0,0⟩
  | _,.leaf true => ⟨1,0,1⟩
  | _,.branch children => combine (fun i => stats (children i))

/-- Every possible prescribed-leaf pattern has the sharp codegree slopes. -/
theorem exponent_bounds {t : ℕ} (p : Pattern t) :
    s t*(stats p).leaves≤(stats p).fixedDeficit ∧
    r t*(stats p).leaves≤(stats p).freeDeficit := by
  induction p with
  | leaf prescribed => cases prescribed <;> norm_num [stats,s,r]
  | @branch t children ih =>
    exact combine_bound t (fun i => stats (children i)) (fun i => (ih i).1)
      (fun i => (ih i).2)

/-- The fixed-root slope is exactly internal constraints per leaf. -/
theorem fixed_slope (t : ℕ) : s t=(2*((4:ℚ)^t-1)/3)/4^t := by
  have h : (4:ℚ)^t≠0 := by positivity
  dsimp [s]
  field_simp

/-- Elementary second-moment arithmetic: failure is at most a constant/A.
Here v bounds the variance and z is the already-established failure probability. -/
theorem second_moment (A c K μ v z : ℝ) (L : ℕ)
    (a : 1≤A) (cp : 0<c) (_kp : 0≤K)
    (mean : c*A^L≤μ) (variance : v≤K*A^(2*L)/A)
    (failure : z*μ^2≤v) (zp : 0≤z) : z≤K/(c^2*A) := by
  have ap : 0<A := by linarith
  have powp : 0<A^L := pow_pos ap _
  have square : c^2*A^(2*L)≤μ^2 := calc
    _ = (c * A^L)^2 := by rw [Nat.mul_comm 2 L, pow_mul, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_pos cp powp).le mean 2
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos cp) ap)).mpr
  have h := mul_le_mul_of_nonneg_left square zp
  have j := (le_div_iff₀ ap).mp (failure.trans variance)
  have power : 0<A^(2*L) := pow_pos ap _
  nlinarith [mul_le_mul_of_nonneg_right h (le_of_lt ap)]

end H2WitnessTreeBounds
#print axioms H2WitnessTreeBounds.exponent_bounds
#print axioms H2WitnessTreeBounds.second_moment
