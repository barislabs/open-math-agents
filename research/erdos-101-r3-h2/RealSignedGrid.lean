import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Tactic

/-!
# Two forbidden finite patterns for Erdos problem 101

The main finite result, `H2PatchSparseRecords.impossible`, rules out a prescribed
pattern of fifteen distinct real planar points under the original no-five condition.
Its fourteen-point base has sixteen required alignments. The last point adds two.
The larger signed grid is excluded by `H2PatchRecords.impossible`.
The density implication needed for the full H2 conjecture remains open.
Research by AI agents by Baris Ari, for the R3 reduction by @ubuwaits.
-/

/-!
Algebraic chart of the 4 by 4 grid elimination.
The theorem full_chart proves the six rational substitutions and then applies
the final two determinant identities. The geometric interpretation of its
six nonzero assumptions is stated in the accompanying checker messages.
The equations are connected to homogeneous coordinates in H2PatchDeterminants.
-/

namespace H2PatchRigidity

noncomputable section

def a (c d : ℝ) := d*(c-1)-c+2
def e (c : ℝ) := c/(c-1)
def k (c d : ℝ) := d+(c+1)/(c-1)
def g (c d : ℝ) := d*(c-1)+c+1
def f (c d : ℝ) := (d*(c-1))^2+2*d*(c-1)-c+2
def h (c d : ℝ) := (c+f c d-2)/(c-1)

def determinant3 (a c f g d e h k : ℝ) :=
  -a*d*f*h-a*d*f*k-a*d*g*h-a*d*g*k+a*d-a*e*h-a*e*k+a*e-c*d*f-c*d*g+c*d-c*h-c*k+c-e*f-e*g+e+f*h+f*k+g*h+g*k-1

def determinant4 (a c d e h k : ℝ) :=
  -a*d*k-a*e*k+a*h+a*k-c*d-c*e+c*h+c+k-1

theorem factor3 (c d : ℝ) (hc : c-1 ≠ 0) :
    determinant3 (a c d) c (f c d) (g c d) d (e c) (h c d) (k c d) =
      -(d*(c-1)+1)^4*(d*(c-1)+2)*(d*(c-1)-c+2)/(c-1)^2 := by
  dsimp [determinant3, a, f, g, e, h, k]
  field_simp [hc]
  ring

theorem factor4 (c d : ℝ) (hc : c-1 ≠ 0) :
    determinant4 (a c d) c d (e c) (h c d) (k c d) =
      (c-2)*(d*(c-1)+1)^2*(d*(c-1)+2)/(c-1)^2 := by
  dsimp [determinant4, a, e, h, f, k]
  field_simp [hc]
  ring

/-- z+1 excludes coincident A2 and B2, while z+2 excludes P21=P01.
Parallel distinct A2 and B2 are allowed by these assumptions. -/
theorem final_chart (c d : ℝ) (hc : c-1 ≠ 0)
    (distinct_lines : d*(c-1)+1 ≠ 0) (distinct_cells : d*(c-1)+2 ≠ 0)
    (eq3 : determinant3 (a c d) c (f c d) (g c d) d (e c) (h c d) (k c d) = 0)
    (eq4 : determinant4 (a c d) c d (e c) (h c d) (k c d) = 0) :
    c = 2 ∧ d = 0 := by
  rw [factor4 c d hc, div_eq_zero_iff] at eq4
  have den : (c-1)^2 ≠ 0 := pow_ne_zero _ hc
  have prod4 := eq4.resolve_right den
  have c2 : c = 2 := by
    have := (mul_eq_zero.mp prod4).resolve_right distinct_cells
    have := (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 distinct_lines)
    linarith
  rw [factor3 c d hc, div_eq_zero_iff] at eq3
  have prod3 := eq3.resolve_right den
  have last : d*(c-1)-c+2 = 0 := by
    apply (mul_eq_zero.mp prod3).resolve_left
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 distinct_lines)) distinct_cells
  constructor
  · exact c2
  · norm_num [c2] at last
    exact last

theorem full_chart (A C F G D E H K : ℝ)
    (c0 : C ≠ 0) (hc : C-1 ≠ 0)
    (lines : D*(C-1)+1 ≠ 0) (g0 : G ≠ 0) (g1 : G-1 ≠ 0) (cells : A+C ≠ 0)
    (eq0 : C*E-C-E=0)
    (eq1 : -A*D-A*E+A*K-C*D-C*E+C*K-K+1=0)
    (eq2 : -D*G-E*G+G*K-K=0)
    (eq3 : determinant3 A C F G D E H K=0)
    (eq4 : determinant4 A C D E H K=0)
    (eq5 : -A*E+C*D-C+E=0)
    (eq6 : -F*K+G*H-G+K=0)
    (eq7 : A*D*G+A*E+C*D*G+C*E-D*F-D*G-E*F-E-G+1=0) :
    C=2 ∧ D=0 ∧ A=0 ∧ E=2 ∧ K=3 ∧ G=3 ∧ F=0 ∧ H=0 := by
  have ee : E=e C := by
    unfold e
    apply (eq_div_iff hc).mpr
    nlinarith only [eq0]
  have aa : A=a C D := by
    rw [ee] at eq5
    dsimp [e] at eq5
    field_simp [hc] at eq5
    apply (mul_left_cancel₀ c0)
    dsimp [a]
    nlinarith only [eq5]
  have kk : K=k C D := by
    rw [ee,aa] at eq1
    dsimp [e,a] at eq1
    field_simp [hc] at eq1
    have factor : (D*(C-1)+1)*(K*(C-1)-(D*(C-1)+C+1))=0 := by
      nlinarith only [eq1]
    have linear := (mul_eq_zero.mp factor).resolve_left lines
    unfold k
    field_simp [hc]
    nlinarith only [linear]
  have gg : G=g C D := by
    rw [ee,kk] at eq2
    dsimp [e,k] at eq2
    field_simp [hc] at eq2
    dsimp [g]
    nlinarith only [eq2]
  have hh : H=(C+F-2)/(C-1) := by
    rw [kk,gg] at eq6
    dsimp [k,g] at eq6
    field_simp [hc] at eq6
    have factor : G*(H*(C-1)-(C+F-2))=0 := by
      rw [gg]
      dsimp [g]
      nlinarith only [eq6]
    have linear := (mul_eq_zero.mp factor).resolve_left g0
    apply (eq_div_iff hc).mpr
    nlinarith only [linear]
  have ff : F=f C D := by
    rw [aa,ee,gg] at eq7
    dsimp [a,e,g] at eq7
    field_simp [hc] at eq7
    have factor : (G-1)*(F-((D*(C-1))^2+2*D*(C-1)-C+2))=0 := by
      rw [gg]
      dsimp [g]
      nlinarith only [eq7]
    have linear := (mul_eq_zero.mp factor).resolve_left g1
    dsimp [f]
    nlinarith only [linear]
  have hhh : H=h C D := by simpa [h,ff] using hh
  have dcells : D*(C-1)+2 ≠ 0 := by
    intro zero
    apply cells
    rw [aa]
    dsimp [a]
    linarith
  have q3 : determinant3 (a C D) C (f C D) (g C D) D (e C) (h C D) (k C D)=0 := by
    simpa only [← aa,← ff,← gg,← ee,← hhh,← kk] using eq3
  have q4 : determinant4 (a C D) C D (e C) (h C D) (k C D)=0 := by
    simpa only [← aa,← ee,← hhh,← kk] using eq4
  obtain ⟨cc,dd⟩ := final_chart C D hc lines dcells q3 q4
  refine ⟨cc,dd,?_,?_,?_,?_,?_,?_⟩ <;>
    simp_all [a,e,k,g,f,h] <;> norm_num

end
end H2PatchRigidity

namespace H2PatchDeterminants

structure HPoint where
  x : ℝ
  y : ℝ
  z : ℝ

def cross (p q : HPoint) : HPoint :=
  ⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩

def det (p q r : HPoint) : ℝ :=
  p.x*(q.y*r.z-q.z*r.y)-p.y*(q.x*r.z-q.z*r.x)+p.z*(q.x*r.y-q.y*r.x)

variable (a c f g d e h k : ℝ)

def row (i : Fin 4) : HPoint :=
  if i.val=0 then ⟨1,0,0⟩ else if i.val=1 then ⟨1,0,-1⟩ else if i.val=2 then ⟨1,-a,-c⟩ else ⟨1,-f,-g⟩
def column (j : Fin 4) : HPoint :=
  if j.val=0 then ⟨0,1,0⟩ else if j.val=1 then ⟨0,1,-1⟩ else if j.val=2 then ⟨-d,1,-e⟩ else ⟨-h,1,-k⟩
def cell (i j : Fin 4) : HPoint := cross (row a c f g i) (column d e h k j)

def E0 : ℝ := c*e-c-e
def E1 : ℝ := -a*d-a*e+a*k-c*d-c*e+c*k-k+1
def E2 : ℝ := -d*g-e*g+g*k-k
def E3 : ℝ := -a*d*f*h-a*d*f*k-a*d*g*h-a*d*g*k+a*d-a*e*h-a*e*k+a*e-
  c*d*f-c*d*g+c*d-c*h-c*k+c-e*f-e*g+e+f*h+f*k+g*h+g*k-1
def E4 : ℝ := -a*d*k-a*e*k+a*h+a*k-c*d-c*e+c*h+c+k-1
def E5 : ℝ := -a*e+c*d-c+e
def E6 : ℝ := -f*k+g*h-g+k
def E7 : ℝ := a*d*g+a*e+c*d*g+c*e-d*f-d*g-e*f-e-g+1

def D (i j i' j' i'' j'' : Fin 4) : ℝ :=
  det (cell a c f g d e h k i j) (cell a c f g d e h k i' j')
    (cell a c f g d e h k i'' j'')

theorem expansion0 : D a c f g d e h k 0 2 1 1 2 0 = E0 c e := by
  norm_num [D,cell,row,column,cross,det,E0]
  ring
theorem expansion1 : D a c f g d e h k 0 3 1 2 2 1 = E1 a c d e k := by
  norm_num [D,cell,row,column,cross,det,E1]
  ring
theorem expansion2 : D a c f g d e h k 0 3 1 2 3 0 = E2 g d e k := by
  norm_num [D,cell,row,column,cross,det,E2]
  ring
theorem expansion3 : D a c f g d e h k 1 3 2 2 3 1 = E3 a c f g d e h k := by
  norm_num [D,cell,row,column,cross,det,E3]
  ring
theorem expansion4 : D a c f g d e h k 0 1 1 2 2 3 = E4 a c d e h k := by
  norm_num [D,cell,row,column,cross,det,E4]
  ring
theorem expansion5 : D a c f g d e h k 0 0 1 1 2 2 = E5 a c d e := by
  norm_num [D,cell,row,column,cross,det,E5]
  ring
theorem expansion6 : D a c f g d e h k 0 0 1 1 3 3 = E6 f g h k := by
  norm_num [D,cell,row,column,cross,det,E6]
  ring
theorem expansion7 : D a c f g d e h k 1 0 2 1 3 2 = E7 a c f g d e := by
  norm_num [D,cell,row,column,cross,det,E7]
  ring

/-- A determinant formulation of both signed-grid diagonal collinearities.
Actual distinct nonzero projective cells are a separate geometric requirement. -/
def Diagonals : Prop := ∀ s : ℤ, s=1 ∨ s= -1 → ∀ i j i' j' i'' j'' : Fin 4,
  (i:ℤ)+s*(j:ℤ)=(i':ℤ)+s*(j':ℤ) →
  (i:ℤ)+s*(j:ℤ)=(i'':ℤ)+s*(j'':ℤ) → D a c f g d e h k i j i' j' i'' j''=0

theorem equations (diag : Diagonals a c f g d e h k) :
    E0 c e=0 ∧ E1 a c d e k=0 ∧ E2 g d e k=0 ∧ E3 a c f g d e h k=0 ∧
    E4 a c d e h k=0 ∧ E5 a c d e=0 ∧ E6 f g h k=0 ∧ E7 a c f g d e=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← expansion0 a c f g d e h k]
    exact diag 1 (Or.inl rfl) 0 2 1 1 2 0 (by norm_num) (by norm_num)
  · rw [← expansion1 a c f g d e h k]
    exact diag 1 (Or.inl rfl) 0 3 1 2 2 1 (by norm_num) (by norm_num)
  · rw [← expansion2 a c f g d e h k]
    exact diag 1 (Or.inl rfl) 0 3 1 2 3 0 (by norm_num) (by norm_num)
  · rw [← expansion3 a c f g d e h k]
    exact diag 1 (Or.inl rfl) 1 3 2 2 3 1 (by norm_num) (by norm_num)
  · rw [← expansion4 a c f g d e h k]
    exact diag (-1) (Or.inr rfl) 0 1 1 2 2 3 (by norm_num) (by norm_num)
  · rw [← expansion5 a c f g d e h k]
    exact diag (-1) (Or.inr rfl) 0 0 1 1 2 2 (by norm_num) (by norm_num)
  · rw [← expansion6 a c f g d e h k]
    exact diag (-1) (Or.inr rfl) 0 0 1 1 3 3 (by norm_num) (by norm_num)
  · rw [← expansion7 a c f g d e h k]
    exact diag (-1) (Or.inr rfl) 1 0 2 1 3 2 (by norm_num) (by norm_num)

end H2PatchDeterminants

namespace H2PatchCombined

open H2PatchDeterminants

def ZeroPoint : HPoint := ⟨0,0,0⟩

/-- Distinct projective points have a nonzero cross product. This also
excludes zero representatives, since every cell has another index. -/
def DistinctCells (a c f g d e h k : ℝ) : Prop :=
  ∀ i j i' j' : Fin 4, (i,j) ≠ (i',j') →
    cross (cell a c f g d e h k i j) (cell a c f g d e h k i' j') ≠ ZeroPoint

theorem normalised_rigidity (a c f g d e h k : ℝ)
    (distinct : DistinctCells a c f g d e h k)
    (diagonals : Diagonals a c f g d e h k) :
    c=2 ∧ d=0 ∧ a=0 ∧ e=2 ∧ k=3 ∧ g=3 ∧ f=0 ∧ h=0 := by
  obtain ⟨eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7⟩ :=
    equations a c f g d e h k diagonals
  have c0 : c ≠ 0 := by
    intro hc
    have ne := distinct 2 0 0 0 (by decide)
    apply ne
    simp [cell,row,column,cross,ZeroPoint,hc]
  have cm1 : c-1 ≠ 0 := by
    intro hc
    dsimp [E0] at eq0
    have cc : c=1 := by linarith only [hc]
    simp [cc] at eq0
  have g0 : g ≠ 0 := by
    intro hg
    have ne := distinct 3 0 0 0 (by decide)
    apply ne
    simp [cell,row,column,cross,ZeroPoint,hg]
  have g1 : g-1 ≠ 0 := by
    intro hg
    have gg : g=1 := by linarith
    have ne := distinct 3 0 1 0 (by decide)
    apply ne
    simp [cell,row,column,cross,ZeroPoint,gg]
  have ac : a+c ≠ 0 := by
    intro hac
    have ne := distinct 2 1 0 1 (by decide)
    apply ne
    have aa : a = -c := by linarith
    simp [cell,row,column,cross,ZeroPoint,aa]
  have ee : e= c/(c-1) := by
    apply (eq_div_iff cm1).mpr
    dsimp [E0] at eq0
    nlinarith only [eq0]
  have aa : a=d*(c-1)-c+2 := by
    dsimp [E5] at eq5
    rw [ee] at eq5
    field_simp [cm1] at eq5
    apply (mul_left_cancel₀ c0)
    nlinarith only [eq5]
  have lines : d*(c-1)+1 ≠ 0 := by
    intro hz
    have dd : d= -1/(c-1) := by
      apply (eq_div_iff cm1).mpr
      linarith only [hz]
    have aaa : a=1-c := by
      rw [aa]
      linarith only [hz]
    have bad : cell a c f g d e h k 2 2 = ZeroPoint := by
      change HPoint.mk ((-a)*(-e)-(-c)*1) ((-c)*(-d)-1*(-e)) (1*1-(-a)*(-d)) =
        HPoint.mk 0 0 0
      rw [aaa,ee,dd]
      congr 1 <;> field_simp [cm1] <;> ring
    have ne := distinct 2 2 0 0 (by decide)
    apply ne
    rw [bad]
    simp [cross,ZeroPoint]
  exact H2PatchRigidity.full_chart a c f g d e h k c0 cm1 lines g0 g1 ac
    eq0 eq1 eq2 eq3 eq4 eq5 eq6 eq7

end H2PatchCombined

namespace H2PatchCovariance

open H2PatchDeterminants

structure FormMatrix where
  r0 : HPoint
  r1 : HPoint
  r2 : HPoint

def scale (t : ℝ) (p : HPoint) : HPoint := ⟨t*p.x,t*p.y,t*p.z⟩
def dot (p q : HPoint) : ℝ := p.x*q.x+p.y*q.y+p.z*q.z
def map (M : FormMatrix) (p : HPoint) : HPoint := ⟨dot M.r0 p,dot M.r1 p,dot M.r2 p⟩
def determinant (M : FormMatrix) : ℝ := det M.r0 M.r1 M.r2
def cof (M : FormMatrix) : FormMatrix :=
  ⟨cross M.r1 M.r2,cross M.r2 M.r0,cross M.r0 M.r1⟩
def transpose (M : FormMatrix) : FormMatrix :=
  ⟨⟨M.r0.x,M.r1.x,M.r2.x⟩,⟨M.r0.y,M.r1.y,M.r2.y⟩,⟨M.r0.z,M.r1.z,M.r2.z⟩⟩
def zero : HPoint := ⟨0,0,0⟩

theorem cross_map (M : FormMatrix) (p q : HPoint) :
    cross (map M p) (map M q) = map (cof M) (cross p q) := by
  change HPoint.mk _ _ _ = HPoint.mk _ _ _
  congr 1 <;> dsimp [map,dot,cof,cross] <;> ring

theorem det_map (M : FormMatrix) (p q r : HPoint) :
    det (map M p) (map M q) (map M r) = determinant M * det p q r := by
  dsimp [map,dot,determinant,det]
  ring

theorem det_cof (M : FormMatrix) : determinant (cof M) = (determinant M)^2 := by
  dsimp [determinant,cof,cross,det]
  ring

theorem cof_cof_map (M : FormMatrix) (p : HPoint) :
    map (cof (cof M)) p = scale (determinant M) (map M p) := by
  change HPoint.mk _ _ _ = HPoint.mk _ _ _
  congr 1 <;> dsimp [map,dot,cof,cross,scale,determinant,det] <;> ring

theorem inverse_identity (M : FormMatrix) (p : HPoint) :
    map (transpose M) (map (cof M) p) = scale (determinant M) p := by
  change HPoint.mk _ _ _ = HPoint.mk _ _ _
  congr 1 <;> dsimp [map,dot,cof,cross,transpose,scale,determinant,det] <;> ring

theorem scale_eq_zero (t : ℝ) (ht : t ≠ 0) (p : HPoint) :
    scale t p = zero ↔ p = zero := by
  cases p with | mk x y z =>
  simp [scale,zero,HPoint.mk.injEq,ht]

theorem cof_map_eq_zero (M : FormMatrix) (hm : determinant M ≠ 0) (p : HPoint) :
    map (cof M) p = zero ↔ p = zero := by
  constructor
  · intro h
    have hh := inverse_identity M p
    rw [h] at hh
    have hz : map (transpose M) zero = zero := by simp [map,dot,zero]
    rw [hz] at hh
    exact (scale_eq_zero _ hm p).mp hh.symm
  · rintro rfl
    simp [map,dot,zero]

theorem inverse_identity' (M : FormMatrix) (p : HPoint) :
    map (transpose (cof M)) (map M p) = scale (determinant M) p := by
  change HPoint.mk _ _ _ = HPoint.mk _ _ _
  congr 1 <;> dsimp [map,dot,cof,cross,transpose,scale,determinant,det] <;> ring

theorem map_eq_zero (M : FormMatrix) (hm : determinant M ≠ 0) (p : HPoint) :
    map M p = zero ↔ p = zero := by
  constructor
  · intro h
    have hh := inverse_identity' M p
    rw [h] at hh
    have hz : map (transpose (cof M)) zero = zero := by simp [map,dot,zero]
    rw [hz] at hh
    exact (scale_eq_zero _ hm p).mp hh.symm
  · rintro rfl
    simp [map,dot,zero]

/-- A change of coordinates of the supporting forms preserves distinctness
of their two intersection points. -/
theorem intersection_cross (M : FormMatrix) (a b c d : HPoint) :
    cross (cross (map M a) (map M b)) (cross (map M c) (map M d)) =
      scale (determinant M) (map M (cross (cross a b) (cross c d))) := by
  rw [cross_map,cross_map,cross_map,cof_cof_map]

theorem intersection_det (M : FormMatrix) (a b c d e f : HPoint) :
    det (cross (map M a) (map M b)) (cross (map M c) (map M d))
      (cross (map M e) (map M f)) =
      (determinant M)^2 * det (cross a b) (cross c d) (cross e f) := by
  rw [cross_map,cross_map,cross_map,det_map,det_cof]

theorem intersection_collinearity_iff (M : FormMatrix) (hm : determinant M ≠ 0)
    (a b c d e f : HPoint) :
    det (cross (map M a) (map M b)) (cross (map M c) (map M d))
      (cross (map M e) (map M f)) = 0 ↔ det (cross a b) (cross c d) (cross e f) = 0 := by
  rw [intersection_det,mul_eq_zero]
  simp [pow_ne_zero 2 hm]

theorem intersection_distinct_iff (M : FormMatrix) (hm : determinant M ≠ 0)
    (a b c d : HPoint) :
    cross (cross (map M a) (map M b)) (cross (map M c) (map M d)) ≠ zero ↔
      cross (cross a b) (cross c d) ≠ zero := by
  rw [intersection_cross]
  exact not_congr ((scale_eq_zero _ hm _).trans (map_eq_zero M hm _))

theorem cross_scale (s t : ℝ) (a b : HPoint) :
    cross (scale s a) (scale t b) = scale (s*t) (cross a b) := by
  change HPoint.mk _ _ _ = HPoint.mk _ _ _
  congr 1 <;> dsimp [scale,cross] <;> ring

theorem det_scale (s t u : ℝ) (a b c : HPoint) :
    det (scale s a) (scale t b) (scale u c) = (s*t*u)*det a b c := by
  dsimp [scale,det]
  ring

theorem scaled_intersection_collinearity (M : FormMatrix) (hm : determinant M ≠ 0)
    (a b c d e f : HPoint) (s t u v w x : ℝ)
    (hs : s≠0) (ht : t≠0) (hu : u≠0) (hv : v≠0) (hw : w≠0) (hx : x≠0) :
    det (cross (scale s (map M a)) (scale t (map M b)))
      (cross (scale u (map M c)) (scale v (map M d)))
      (cross (scale w (map M e)) (scale x (map M f))) = 0 ↔
      det (cross a b) (cross c d) (cross e f) = 0 := by
  rw [cross_scale,cross_scale,cross_scale,det_scale,mul_eq_zero]
  simp only [mul_ne_zero (mul_ne_zero (mul_ne_zero hs ht) (mul_ne_zero hu hv)) (mul_ne_zero hw hx), false_or]
  exact intersection_collinearity_iff M hm a b c d e f

theorem scaled_intersection_distinct (M : FormMatrix) (hm : determinant M ≠ 0)
    (a b c d : HPoint) (s t u v : ℝ) (hs : s≠0) (ht : t≠0) (hu : u≠0) (hv : v≠0) :
    cross (cross (scale s (map M a)) (scale t (map M b)))
      (cross (scale u (map M c)) (scale v (map M d))) ≠ zero ↔
      cross (cross a b) (cross c d) ≠ zero := by
  rw [cross_scale,cross_scale,cross_scale]
  exact (not_congr (scale_eq_zero _ (mul_ne_zero (mul_ne_zero hs ht) (mul_ne_zero hu hv)) _)).trans
    (intersection_distinct_iff M hm a b c d)

end H2PatchCovariance

/-! Projective-frame construction directly from four homogeneous supporting
covectors. Cramer's formula supplies an invertible coordinate map. Nonzero
determinants of the four baseline triples give all required chart coefficients.
The common-intersection identity derives those determinant tests from distinct
projective cells. -/

namespace H2PatchFrame

open Module

abbrev V := Fin 3 → ℝ

variable (A B C : ℝ)

noncomputable def forward (p : V) : V := ![-p 0/A+p 2/C,p 1/B,-p 2/C]
def backward (p : V) : V := ![-A*(p 0+p 2),B*p 1,-C*p 2]

noncomputable def frame (a : A≠0) (b : B≠0) (c : C≠0) : V ≃ₗ[ℝ] V where
  toFun := forward A B C
  invFun := backward A B C
  map_add' p q := by
    ext i
    fin_cases i <;> simp [forward] <;> ring
  map_smul' r p := by
    ext i
    fin_cases i <;> simp [forward] <;> ring
  left_inv p := by
    ext i
    fin_cases i <;> simp [forward,backward] <;> field_simp
    ring
  right_inv p := by
    ext i
    fin_cases i <;> simp [forward,backward] <;> field_simp
    ring

theorem baseline_images (a : A≠0) (b : B≠0) (c : C≠0) :
    frame A B C a b c ![-A,0,0]=![1,0,0] ∧
    frame A B C a b c ![0,B,0]=![0,1,0] ∧
    frame A B C a b c ![0,0,C]=![1,0,-1] ∧
    frame A B C a b c ![A,B,C]=![0,1,-1] := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp [frame,forward,a,b,c]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The first three covectors form the supplied basis. The fourth has all
three nonzero coefficients, expressing general position of the four lines. -/
noncomputable def abstractFrame (basis : Basis (Fin 3) ℝ E)
    (a : A≠0) (b : B≠0) (c : C≠0) : E ≃ₗ[ℝ] V :=
  basis.equivFun.trans (frame A B C a b c)

def cross (p q : V) : V :=
  ![p 1*q 2-p 2*q 1,p 2*q 0-p 0*q 2,p 0*q 1-p 1*q 0]

def triple (p q r : V) : ℝ :=
  p 0*(q 1*r 2-q 2*r 1)-p 1*(q 0*r 2-q 2*r 0)+p 2*(q 0*r 1-q 1*r 0)

noncomputable def coordinates (r₀ c₀ r₁ p : V) : V :=
  ![triple p c₀ r₁/triple r₀ c₀ r₁,
    triple r₀ p r₁/triple r₀ c₀ r₁,triple r₀ c₀ p/triple r₀ c₀ r₁]

def reconstruct (r₀ c₀ r₁ p : V) : V := p 0 • r₀+p 1 • c₀+p 2 • r₁

/-- Cramer's formula constructs the frame directly from three raw covectors. -/
noncomputable def rawCoordinates (r₀ c₀ r₁ : V) (independent : triple r₀ c₀ r₁≠0) : V ≃ₗ[ℝ] V where
  toFun := coordinates r₀ c₀ r₁
  invFun := reconstruct r₀ c₀ r₁
  map_add' p q := by
    ext i
    fin_cases i <;> simp [coordinates,triple] <;> ring
  map_smul' s p := by
    ext i
    fin_cases i <;> simp [coordinates,triple] <;> ring
  left_inv p := by
    ext i
    fin_cases i <;> simp [reconstruct,coordinates] <;> field_simp <;>
      simp [triple] <;> ring
  right_inv p := by
    ext i
    fin_cases i <;> simp [reconstruct,coordinates] <;> field_simp <;>
      simp [triple] <;> ring

@[simp] theorem triple_repeat_left (p q : V) : triple p p q=0 := by unfold triple; ring
@[simp] theorem triple_repeat_right (p q : V) : triple p q q=0 := by unfold triple; ring
@[simp] theorem triple_repeat_outer (p q : V) : triple p q p=0 := by unfold triple; ring

theorem raw_baselines (r₀ c₀ r₁ : V) (independent : triple r₀ c₀ r₁≠0) :
    rawCoordinates r₀ c₀ r₁ independent r₀=![1,0,0] ∧
    rawCoordinates r₀ c₀ r₁ independent c₀=![0,1,0] ∧
    rawCoordinates r₀ c₀ r₁ independent r₁=![0,0,1] := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp [rawCoordinates,coordinates,independent]

/-- Nonconcurrence of every baseline triple gives all three nonzero
coordinates required to normalise the fourth baseline. -/
theorem fourth_coordinates (r₀ c₀ r₁ c₁ : V)
    (independent : triple r₀ c₀ r₁≠0)
    (first : triple c₁ c₀ r₁≠0) (second : triple r₀ c₁ r₁≠0)
    (third : triple r₀ c₀ c₁≠0) :
    coordinates r₀ c₀ r₁ c₁ 0≠0 ∧ coordinates r₀ c₀ r₁ c₁ 1≠0 ∧
      coordinates r₀ c₀ r₁ c₁ 2≠0 := by
  simpa [coordinates] using
    And.intro (div_ne_zero first independent)
      (And.intro (div_ne_zero second independent) (div_ne_zero third independent))

theorem common_intersection (p q r : V) :
    cross (cross p q) (cross r q) = -triple p q r • q := by
  ext i
  fin_cases i <;> simp [cross,triple] <;> ring

/-- Distinct cells on one supporting line certify the required nonzero
determinant of the three supporting covectors. -/
theorem nonconcurrent (p q r : V)
    (distinct : cross (cross p q) (cross r q)≠0) : triple p q r≠0 := by
  intro zero
  apply distinct
  rw [common_intersection,zero]
  simp

theorem raw_normalisation (r₀ c₀ r₁ c₁ : V)
    (independent : triple r₀ c₀ r₁≠0)
    (first : triple c₁ c₀ r₁≠0) (second : triple r₀ c₁ r₁≠0)
    (third : triple r₀ c₀ c₁≠0) :
    ∃ A B C : ℝ, A≠0 ∧ B≠0 ∧ C≠0 ∧ ∃ T : V ≃ₗ[ℝ] V,
      T (-A • r₀)=![1,0,0] ∧ T (B • c₀)=![0,1,0] ∧
      T (C • r₁)=![1,0,-1] ∧ T c₁=![0,1,-1] := by
  let raw := rawCoordinates r₀ c₀ r₁ independent
  let A := coordinates r₀ c₀ r₁ c₁ 0
  let B := coordinates r₀ c₀ r₁ c₁ 1
  let C := coordinates r₀ c₀ r₁ c₁ 2
  obtain ⟨an,bn,cn⟩ := fourth_coordinates r₀ c₀ r₁ c₁ independent first second third
  let T := raw.trans (frame A B C an bn cn)
  obtain ⟨h₀,h₁,h₂⟩ := raw_baselines r₀ c₀ r₁ independent
  have s₀ : raw (-A • r₀)=![-A,0,0] := by
    rw [map_smul,h₀]
    ext i
    fin_cases i <;> simp
  have s₁ : raw (B • c₀)=![0,B,0] := by
    rw [map_smul,h₁]
    ext i
    fin_cases i <;> simp
  have s₂ : raw (C • r₁)=![0,0,C] := by
    rw [map_smul,h₂]
    ext i
    fin_cases i <;> simp
  have s₃ : raw c₁=![A,B,C] := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨f₀,f₁,f₂,f₃⟩ := baseline_images A B C an bn cn
  refine ⟨A,B,C,an,bn,cn,T,?_,?_,?_,?_⟩
  · change frame A B C an bn cn (raw (-A • r₀))= _
    rw [s₀]
    exact f₀
  · change frame A B C an bn cn (raw (B • c₀))= _
    rw [s₁]
    exact f₁
  · change frame A B C an bn cn (raw (C • r₁))= _
    rw [s₂]
    exact f₂
  · change frame A B C an bn cn (raw c₁)= _
    rw [s₃]
    exact f₃

/-- Distinct intersections with the two baseline columns make row scaling legitimate. -/
theorem row_coefficient (p : V)
    (distinct : cross (cross p ![0,1,0]) (cross p ![0,1,-1]) ≠ 0) : p 0≠0 := by
  intro eq
  apply distinct
  ext i
  fin_cases i <;> simp [cross,eq]

/-- Distinct intersections with the two baseline rows make column scaling legitimate. -/
theorem column_coefficient (p : V)
    (distinct : cross (cross ![1,0,0] p) (cross ![1,0,-1] p) ≠ 0) : p 1≠0 := by
  intro eq
  apply distinct
  ext i
  fin_cases i <;> simp [cross,eq]

theorem normalise_row (p : V) (nonzero : p 0≠0) :
    ∃ a c : ℝ, (p 0)⁻¹ • p = ![1,-a,-c] := by
  refine ⟨-(p 1/p 0),-(p 2/p 0),?_⟩
  ext i
  fin_cases i <;> simp [nonzero,div_eq_mul_inv,mul_comm]
  ring

theorem normalise_column (p : V) (nonzero : p 1≠0) :
    ∃ d e : ℝ, (p 1)⁻¹ • p = ![-d,1,-e] := by
  refine ⟨-(p 0/p 1),-(p 2/p 1),?_⟩
  ext i
  fin_cases i <;> simp [nonzero,div_eq_mul_inv,mul_comm]

end H2PatchFrame

namespace H2PatchProjective

open H2PatchDeterminants H2PatchCovariance

def Distinct (R C : Fin 4 → HPoint) : Prop :=
  ∀ i j i' j', (i,j)≠(i',j') → cross (cross (R i) (C j)) (cross (R i') (C j'))≠zero

def Diagonal (R C : Fin 4 → HPoint) : Prop :=
  ∀ s : ℤ, s=1 ∨ s= -1 → ∀ i j i' j' i'' j'' : Fin 4,
  (i:ℤ)+s*(j:ℤ)=(i':ℤ)+s*(j':ℤ) →
  (i:ℤ)+s*(j:ℤ)=(i'':ℤ)+s*(j'':ℤ) →
  det (cross (R i) (C j)) (cross (R i') (C j')) (cross (R i'') (C j''))=0

theorem first_common (p q r : HPoint) :
    cross (cross p q) (cross p r)=scale (det p q r) p := by
  change HPoint.mk _ _ _=HPoint.mk _ _ _
  congr 1 <;> dsimp [cross,scale,det] <;> ring

theorem second_common (p q r : HPoint) :
    cross (cross p q) (cross r q)=scale (-det p q r) q := by
  change HPoint.mk _ _ _=HPoint.mk _ _ _
  congr 1 <;> dsimp [cross,scale,det] <;> ring

theorem raw_baseline_determinants (R C : Fin 4 → HPoint) (distinct : Distinct R C) :
    det (R 0) (C 0) (R 1)≠0 ∧ det (C 1) (C 0) (R 1)≠0 ∧
    det (R 0) (C 1) (R 1)≠0 ∧ det (R 0) (C 0) (C 1)≠0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro bad
    have ne := distinct 0 0 1 0 (by decide)
    apply ne
    rw [second_common,bad]
    simp [scale,zero]
  · intro bad
    have eq : det (R 1) (C 0) (C 1)= -det (C 1) (C 0) (R 1) := by dsimp [det]; ring
    have ne := distinct 1 0 1 1 (by decide)
    apply ne
    rw [first_common,eq,bad]
    simp [scale,zero]
  · intro bad
    have ne := distinct 0 1 1 1 (by decide)
    apply ne
    rw [second_common,bad]
    simp [scale,zero]
  · intro bad
    have ne := distinct 0 0 0 1 (by decide)
    apply ne
    rw [first_common,bad]
    simp [scale,zero]

/-- A presentation records the actual invertible map and every nonzero
rescaling of a raw supporting covector. -/
structure Presentation (R C : Fin 4 → HPoint) where
  a : ℝ
  c : ℝ
  f : ℝ
  g : ℝ
  d : ℝ
  e : ℝ
  h : ℝ
  k : ℝ
  M : FormMatrix
  invertible : determinant M≠0
  rs : Fin 4 → ℝ
  cs : Fin 4 → ℝ
  rn : ∀ i, rs i≠0
  cn : ∀ j, cs j≠0
  rows : ∀ i, row a c f g i=scale (rs i) (map M (R i))
  columns : ∀ j, column d e h k j=scale (cs j) (map M (C j))

theorem rigid_of_presentation (R C : Fin 4 → HPoint)
    (presentation : Presentation R C) (distinct : Distinct R C) (diagonal : Diagonal R C) :
    det (R 0) (R 1) (R 2)=0 ∧ det (R 0) (R 1) (R 3)=0 ∧
    det (C 0) (C 1) (C 2)=0 ∧ det (C 0) (C 1) (C 3)=0 := by
  rcases presentation with ⟨a,c,f,g,d,e,h,k,M,mi,rs,cs,rn,cn,rows,columns⟩
  have chartDistinct : H2PatchCombined.DistinctCells a c f g d e h k := by
    intro i j i' j' ne
    change cross (cross (row a c f g i) (column d e h k j))
      (cross (row a c f g i') (column d e h k j'))≠zero
    rw [rows,rows,columns,columns]
    exact (scaled_intersection_distinct M mi (R i) (C j) (R i') (C j')
      (rs i) (cs j) (rs i') (cs j') (rn i) (cn j) (rn i') (cn j')).mpr
      (distinct i j i' j' ne)
  have chartDiagonal : Diagonals a c f g d e h k := by
    intro s hs i j i' j' i'' j'' eq₁ eq₂
    change det (cross (row a c f g i) (column d e h k j))
      (cross (row a c f g i') (column d e h k j'))
      (cross (row a c f g i'') (column d e h k j''))=0
    rw [rows,rows,rows,columns,columns,columns]
    exact (scaled_intersection_collinearity M mi (R i) (C j) (R i') (C j')
      (R i'') (C j'') (rs i) (cs j) (rs i') (cs j') (rs i'') (cs j'')
      (rn i) (cn j) (rn i') (cn j') (rn i'') (cn j'')).mpr
      (diagonal s hs i j i' j' i'' j'' eq₁ eq₂)
  obtain ⟨cc,dd,aa,ee,kk,gg,ff,hh⟩ :=
    H2PatchCombined.normalised_rigidity a c f g d e h k chartDistinct chartDiagonal
  have rzero (i : Fin 4) : det (row a c f g 0) (row a c f g 1) (row a c f g i)=0 := by
    fin_cases i <;> simp [row,aa,cc,ff,gg,det]
  have czero (i : Fin 4) : det (column d e h k 0) (column d e h k 1) (column d e h k i)=0 := by
    fin_cases i <;> simp [column,dd,ee,hh,kk,det]
  have rraw (i) : det (R 0) (R 1) (R i)=0 := by
    have eq := rzero i
    rw [rows,rows,rows,det_scale,det_map] at eq
    have h := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (mul_ne_zero (rn 0) (rn 1)) (rn i))
    exact (mul_eq_zero.mp h).resolve_left mi
  have craw (i) : det (C 0) (C 1) (C i)=0 := by
    have eq := czero i
    rw [columns,columns,columns,det_scale,det_map] at eq
    have h := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (mul_ne_zero (cn 0) (cn 1)) (cn i))
    exact (mul_eq_zero.mp h).resolve_left mi
  exact ⟨rraw 2,rraw 3,craw 2,craw 3⟩

end H2PatchProjective

namespace H2PatchMatrixBridge

open H2PatchFrame H2PatchDeterminants
open H2PatchCovariance

def fromV (p : V) : HPoint := ⟨p 0,p 1,p 2⟩
def toV (p : HPoint) : V := ![p.x,p.y,p.z]

theorem to_from (p : V) : toV (fromV p)=p := by
  ext i
  fin_cases i <;> rfl

theorem from_to (p : HPoint) : fromV (toV p)=p := by cases p; rfl

theorem from_zero_iff (p : V) : fromV p=H2PatchCovariance.zero ↔ p=0 := by
  constructor
  · intro eq
    have h := congrArg toV eq
    have hz : toV H2PatchCovariance.zero=(0:V) := by
      ext i
      fin_cases i <;> rfl
    simpa only [to_from,hz] using h
  · rintro rfl
    rfl

theorem from_cross (p q : V) :
    fromV (H2PatchFrame.cross p q)=H2PatchDeterminants.cross (fromV p) (fromV q) := rfl

theorem from_smul (r : ℝ) (p : V) :
    fromV (r • p)=H2PatchCovariance.scale r (fromV p) := rfl

theorem from_triple (p q r : V) :
    H2PatchFrame.triple p q r=H2PatchDeterminants.det (fromV p) (fromV q) (fromV r) := rfl

def basis0 : V := ![1,0,0]
def basis1 : V := ![0,1,0]
def basis2 : V := ![0,0,1]

noncomputable def matrix (T : V ≃ₗ[ℝ] V) : FormMatrix :=
  ⟨⟨T basis0 0,T basis1 0,T basis2 0⟩,
   ⟨T basis0 1,T basis1 1,T basis2 1⟩,
   ⟨T basis0 2,T basis1 2,T basis2 2⟩⟩

theorem expansion (p : V) : p=p 0 • basis0+p 1 • basis1+p 2 • basis2 := by
  ext i
  fin_cases i <;> simp [basis0,basis1,basis2]

theorem map_matrix (T : V ≃ₗ[ℝ] V) (p : V) :
    H2PatchCovariance.map (matrix T) (fromV p)=fromV (T p) := by
  have eq : T p = p 0 • T basis0+p 1 • T basis1+p 2 • T basis2 := by
    conv_lhs => rw [expansion p]
    simp
  change HPoint.mk _ _ _ = HPoint.mk _ _ _
  congr 1
  · have h:=congrArg (fun v : V => v 0) eq
    dsimp [matrix,H2PatchCovariance.map,dot,fromV]
    simpa [mul_comm] using h.symm
  · have h:=congrArg (fun v : V => v 1) eq
    dsimp [matrix,H2PatchCovariance.map,dot,fromV]
    simpa [mul_comm] using h.symm
  · have h:=congrArg (fun v : V => v 2) eq
    dsimp [matrix,H2PatchCovariance.map,dot,fromV]
    simpa [mul_comm] using h.symm

theorem determinant_matrix (T : V ≃ₗ[ℝ] V) :
    H2PatchCovariance.determinant (matrix T) ≠ 0 := by
  have h := det_map (matrix T.symm)
    (H2PatchCovariance.map (matrix T) (fromV basis0))
    (H2PatchCovariance.map (matrix T) (fromV basis1))
    (H2PatchCovariance.map (matrix T) (fromV basis2))
  simp only [map_matrix,T.symm_apply_apply] at h
  rw [← map_matrix T basis0,← map_matrix T basis1,← map_matrix T basis2,det_map] at h
  have unit : H2PatchDeterminants.det (fromV basis0) (fromV basis1) (fromV basis2)=1 := by
    norm_num [fromV,basis0,basis1,basis2,H2PatchDeterminants.det]
    rfl
  rw [unit,mul_one] at h
  intro zero
  rw [zero,mul_zero] at h
  norm_num at h

end H2PatchMatrixBridge

namespace H2PatchPresentation

open H2PatchDeterminants H2PatchCovariance H2PatchMatrixBridge H2PatchProjective

theorem scale_one (p : HPoint) : scale 1 p=p := by cases p; simp [scale]

theorem row_form (p : HPoint) (hx : p.x≠0) :
    scale p.x⁻¹ p = ⟨1,-(-(p.y/p.x)),-(-(p.z/p.x))⟩ := by
  change HPoint.mk _ _ _=HPoint.mk _ _ _
  congr 1 <;> simp [hx,div_eq_mul_inv,mul_comm]

theorem column_form (p : HPoint) (hy : p.y≠0) :
    scale p.y⁻¹ p = ⟨-(-(p.x/p.y)),1,-(-(p.z/p.y))⟩ := by
  change HPoint.mk _ _ _=HPoint.mk _ _ _
  congr 1 <;> simp [hy,div_eq_mul_inv,mul_comm]

noncomputable def presentation (R C : Fin 4 → HPoint)
    (distinct : Distinct R C) : Presentation R C := Classical.choice (show Nonempty (Presentation R C) from by
  obtain ⟨i,f,s,t⟩ := raw_baseline_determinants R C distinct
  obtain ⟨A,B,D,an,bn,dn,T,r0,c0,r1,c1⟩ :=
    H2PatchFrame.raw_normalisation (toV (R 0)) (toV (C 0)) (toV (R 1)) (toV (C 1))
      (by simpa only [from_triple,from_to] using i)
      (by simpa only [from_triple,from_to] using f)
      (by simpa only [from_triple,from_to] using s)
      (by simpa only [from_triple,from_to] using t)
  let M := matrix T
  have mi : determinant M≠0 := determinant_matrix T
  have transfer (p : HPoint) (z : ℝ) :
      fromV (T (z • toV p))=scale z (map M p) := by
    rw [map_smul,from_smul,← map_matrix,from_to]
  have br0 : scale (-A) (map M (R 0))=⟨1,0,0⟩ := by
    have hh := congrArg fromV r0
    rw [transfer] at hh
    exact hh
  have br1 : scale D (map M (R 1))=⟨1,0,-1⟩ := by
    have hh := congrArg fromV r1
    rw [transfer] at hh
    exact hh
  have bc0 : scale B (map M (C 0))=⟨0,1,0⟩ := by
    have hh := congrArg fromV c0
    rw [transfer] at hh
    exact hh
  have bc1 : map M (C 1)=⟨0,1,-1⟩ := by
    have hh := congrArg fromV c1
    rw [← map_matrix,from_to] at hh
    exact hh
  have rx (i : Fin 4) : (map M (R i)).x≠0 := by
    intro bad
    have ne := (scaled_intersection_distinct M mi (R i) (C 0) (R i) (C 1)
      1 B 1 1 (by norm_num) bn (by norm_num) (by norm_num)).mpr
      (distinct i 0 i 1 (by intro h; have := congrArg Prod.snd h; norm_num at this))
    simp only [scale_one] at ne
    rw [bc0,bc1] at ne
    apply ne
    simp [cross,bad,zero]
  have cy (j : Fin 4) : (map M (C j)).y≠0 := by
    intro bad
    have ne := (scaled_intersection_distinct M mi (R 0) (C j) (R 1) (C j)
      (-A) 1 D 1 (neg_ne_zero.mpr an) (by norm_num) dn (by norm_num)).mpr
      (distinct 0 j 1 j (by intro h; have := congrArg Prod.fst h; norm_num at this))
    simp only [scale_one] at ne
    rw [br0,br1] at ne
    apply ne
    simp [cross,bad,zero]
  let p := map M (R 2)
  let q := map M (R 3)
  let u := map M (C 2)
  let v := map M (C 3)
  refine ⟨⟨-(p.y/p.x),-(p.z/p.x),-(q.y/q.x),-(q.z/q.x),
    -(u.x/u.y),-(u.z/u.y),-(v.x/v.y),-(v.z/v.y),M,mi,
    ![-A,D,p.x⁻¹,q.x⁻¹],![B,1,u.y⁻¹,v.y⁻¹],?_,?_,?_,?_⟩⟩
  · intro i
    fin_cases i <;> simp [an,dn,inv_ne_zero (rx 2),inv_ne_zero (rx 3),p,q]
  · intro j
    fin_cases j <;> simp [bn,inv_ne_zero (cy 2),inv_ne_zero (cy 3),u,v]
  · intro i
    fin_cases i
    · simpa [row] using br0.symm
    · simpa [row] using br1.symm
    · simpa [row,p] using (row_form p (rx 2)).symm
    · simpa [row,q] using (row_form q (rx 3)).symm
  · intro j
    fin_cases j
    · simpa [column] using bc0.symm
    · simpa [column,scale_one] using bc1.symm
    · simpa [column,u] using (column_form u (cy 2)).symm
    · simpa [column,v] using (column_form v (cy 3)).symm

)

end H2PatchPresentation

namespace H2PatchProjective

open H2PatchDeterminants

theorem projective_rigidity (R C : Fin 4 → HPoint)
    (distinct : Distinct R C) (diagonal : Diagonal R C) :
    det (R 0) (R 1) (R 2)=0 ∧ det (R 0) (R 1) (R 3)=0 ∧
    det (C 0) (C 1) (C 2)=0 ∧ det (C 0) (C 1) (C 3)=0 := by
  exact rigid_of_presentation R C (H2PatchPresentation.presentation R C distinct) distinct diagonal

theorem projective_rigidityV (R C : Fin 4 → H2PatchFrame.V)
    (distinct : ∀ i j i' j', (i,j)≠(i',j') →
      H2PatchFrame.cross (H2PatchFrame.cross (R i) (C j))
        (H2PatchFrame.cross (R i') (C j'))≠0)
    (diagonal : ∀ s : ℤ, s=1 ∨ s= -1 → ∀ i j i' j' i'' j'' : Fin 4,
      (i:ℤ)+s*(j:ℤ)=(i':ℤ)+s*(j':ℤ) →
      (i:ℤ)+s*(j:ℤ)=(i'':ℤ)+s*(j'':ℤ) →
      H2PatchFrame.triple (H2PatchFrame.cross (R i) (C j))
        (H2PatchFrame.cross (R i') (C j')) (H2PatchFrame.cross (R i'') (C j''))=0) :
    H2PatchFrame.triple (R 0) (R 1) (R 2)=0 ∧ H2PatchFrame.triple (R 0) (R 1) (R 3)=0 ∧
    H2PatchFrame.triple (C 0) (C 1) (C 2)=0 ∧ H2PatchFrame.triple (C 0) (C 1) (C 3)=0 := by
  let RH := fun i => H2PatchMatrixBridge.fromV (R i)
  let CH := fun i => H2PatchMatrixBridge.fromV (C i)
  have hd : Distinct RH CH := by
    intro i j i' j' ne bad
    have eq : H2PatchMatrixBridge.fromV
        (H2PatchFrame.cross (H2PatchFrame.cross (R i) (C j))
          (H2PatchFrame.cross (R i') (C j')))=H2PatchCovariance.zero := by
      simpa only [RH,CH,← H2PatchMatrixBridge.from_cross] using bad
    exact distinct i j i' j' ne ((H2PatchMatrixBridge.from_zero_iff _).mp eq)
  have hg : Diagonal RH CH := by
    intro s hs i j i' j' i'' j'' eq₁ eq₂
    simpa only [RH,CH,← H2PatchMatrixBridge.from_cross,← H2PatchMatrixBridge.from_triple]
      using diagonal s hs i j i' j' i'' j'' eq₁ eq₂
  simpa only [RH,CH,← H2PatchMatrixBridge.from_triple] using projective_rigidity RH CH hd hg

end H2PatchProjective

namespace H2PatchOverlap

open H2PatchFrame

def dot (u v : V) : ℝ := u 0*v 0+u 1*v 1+u 2*v 2

def Distinct {m n : ℕ} (R : Fin m → V) (C : Fin n → V) : Prop :=
  ∀ i j i' j', (i,j) ≠ (i',j') →
    cross (cross (R i) (C j)) (cross (R i') (C j')) ≠ 0

def Diagonal {m n : ℕ} (R : Fin m → V) (C : Fin n → V) : Prop :=
  ∀ s : ℤ, s=1 ∨ s= -1 → ∀ i j i' j' i'' j'',
    (i.val : ℤ)+s*j.val=(i'.val : ℤ)+s*j'.val →
    (i.val : ℤ)+s*j.val=(i''.val : ℤ)+s*j''.val →
    triple (cross (R i) (C j)) (cross (R i') (C j'))
      (cross (R i'') (C j''))=0

def shift (s : Fin 2) (i : Fin 4) : Fin 5 := ⟨i.val+s.val,by omega⟩

theorem restrict_distinct (R : Fin 5 → V) (C : Fin 4 → V)
    (h : Distinct R C) (s : Fin 2) :
    Distinct (fun i => R (shift s i)) C := by
  intro i j i' j' ne
  apply h
  intro eq
  have hi : shift s i = shift s i' := congrArg Prod.fst eq
  have hj : j = j' := congrArg Prod.snd eq
  have hv := congrArg Fin.val hi
  have ieq : i=i' := Fin.ext (by simpa [shift] using hv)
  exact ne (by simp [ieq,hj])

theorem restrict_diagonal (R : Fin 5 → V) (C : Fin 4 → V)
    (h : Diagonal R C) (s : Fin 2) :
    Diagonal (fun i => R (shift s i)) C := by
  intro sign hs i j i' j' i'' j'' first second
  apply h sign hs (shift s i) j (shift s i') j' (shift s i'') j''
  · simp only [shift,Nat.cast_add]
    linarith
  · simp only [shift,Nat.cast_add]
    linarith

/-- The exact four-row pencil conclusion needed from projective rigidity. -/
def RowPencil4 : Prop :=
  ∀ R C : Fin 4 → V, Distinct R C → Diagonal R C →
    triple (R 0) (R 1) (R 2)=0 ∧ triple (R 0) (R 1) (R 3)=0

theorem five_rows_common (pencil : RowPencil4) (R : Fin 5 → V) (C : Fin 4 → V)
    (distinct : Distinct R C) (diagonal : Diagonal R C) :
    ∃ p : V, p ≠ 0 ∧ ∀ i, dot (R i) p=0 := by
  have first := pencil (fun i => R (shift 0 i)) C
    (restrict_distinct R C distinct 0) (restrict_diagonal R C diagonal 0)
  have second := pencil (fun i => R (shift 1 i)) C
    (restrict_distinct R C distinct 1) (restrict_diagonal R C diagonal 1)
  change triple (R 0) (R 1) (R 2)=0 ∧ triple (R 0) (R 1) (R 3)=0 at first
  change triple (R 1) (R 2) (R 3)=0 ∧ triple (R 1) (R 2) (R 4)=0 at second
  have independent := nonconcurrent (R 1) (C 0) (R 2)
    (distinct 1 0 2 0 (by decide))
  have nonzero : cross (R 1) (R 2) ≠ 0 := by
    intro eq
    apply independent
    have ident : triple (R 1) (C 0) (R 2) = -dot (C 0) (cross (R 1) (R 2)) := by
      unfold triple dot cross
      simp
      ring
    rw [ident,eq]
    simp [dot]
  refine ⟨cross (R 1) (R 2),nonzero,?_⟩
  intro i
  have ident : dot (R i) (cross (R 1) (R 2)) = triple (R 1) (R 2) (R i) := by
    unfold dot cross triple
    simp
    ring
  rw [ident]
  fin_cases i
  · change triple (R 1) (R 2) (R 0)=0
    have cyclic : triple (R 1) (R 2) (R 0)=triple (R 0) (R 1) (R 2) := by
      unfold triple
      ring
    rw [cyclic]
    exact first.1
  · exact triple_repeat_outer ..
  · exact triple_repeat_right ..
  · exact second.1
  · exact second.2

end H2PatchOverlap

namespace H2PatchFiveRows

open H2PatchFrame H2PatchOverlap

theorem row_pencil_four : RowPencil4 := by
  intro R C distinct diagonal
  have h := H2PatchProjective.projective_rigidityV R C distinct diagonal
  exact ⟨h.1,h.2.1⟩

/-- A raw five-by-four signed grid forces its five row forms to vanish at
one common nonzero projective point. -/
theorem five_rows_common (R : Fin 5 → V) (C : Fin 4 → V)
    (distinct : Distinct R C) (diagonal : Diagonal R C) :
    ∃ p : V, p ≠ 0 ∧ ∀ i, dot (R i) p=0 :=
  H2PatchOverlap.five_rows_common row_pencil_four R C distinct diagonal

end H2PatchFiveRows

namespace H2PatchAffine

open EuclideanGeometry H2PatchFrame H2PatchOverlap

def liftPoint (x : ℝ²) : V := ![x 0, x 1, 1]

/-- Five distinct dots of the exact H2 point set cannot satisfy one
nonzero homogeneous linear equation. The row forms are lifts of the dots. -/
theorem no_common (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (A : Fin 5 → ℝ²) (inside : ∀ i, A i ∈ T) (inj : Function.Injective A) :
    ¬ ∃ p : V, p ≠ 0 ∧ ∀ i, dot (liftPoint (A i)) p = 0 := by
  rintro ⟨p, nz, on⟩
  have eqn (i : Fin 5) : A i 0 * p 0 + A i 1 * p 1 + p 2 = 0 := by
    simpa [dot, liftPoint] using on i
  apply cap (Set.range A) (by rintro _ ⟨i,rfl⟩; exact inside i)
    (Set.finite_range A) (by simp [Set.ncard_range_of_injective inj])
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨A 0, !₂[-p 1, p 0], ?_⟩
  rintro _ ⟨i,rfl⟩
  by_cases nx : p 0 = 0
  · have ny : p 1 ≠ 0 := by
      intro h
      have c : p 2 = 0 := by simpa [nx, h] using eqn 0
      exact nz (by ext j; fin_cases j <;> assumption)
    refine ⟨(A i 0 - A 0 0) / (-p 1), ?_⟩
    ext j
    fin_cases j
    · change A i 0 = (A i 0 - A 0 0) / (-p 1) * (-p 1) + A 0 0
      field_simp
      ring
    · change A i 1 = (A i 0 - A 0 0) / (-p 1) * p 0 + A 0 1
      rw [nx, mul_zero, zero_add]
      apply mul_right_cancel₀ ny
      have ei := eqn i
      have e0 := eqn 0
      simp only [nx, mul_zero, zero_add] at ei e0
      linarith
  · refine ⟨(A i 1 - A 0 1) / p 0, ?_⟩
    ext j
    fin_cases j
    · change A i 0 = (A i 1 - A 0 1) / p 0 * (-p 1) + A 0 0
      field_simp
      nlinarith only [eqn i, eqn 0]
    · change A i 1 = (A i 1 - A 0 1) / p 0 * p 0 + A 0 1
      field_simp
      ring

/-- Under the no-five hypothesis used by Erdős 101, the signed-diagonal
pattern on five rows and four columns is impossible, in arbitrary coordinates. -/
theorem signed_grid_impossible (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (A : Fin 5 → ℝ²) (inside : ∀ i, A i ∈ T) (inj : Function.Injective A)
    (C : Fin 4 → V) (distinct : Distinct (liftPoint ∘ A) C)
    (diagonal : Diagonal (liftPoint ∘ A) C) : False :=
  no_common T cap A inside inj
    (H2PatchFiveRows.five_rows_common (liftPoint ∘ A) C distinct diagonal)

end H2PatchAffine

namespace H2PatchAffineCross

open EuclideanGeometry H2PatchFrame H2PatchAffine

theorem mem_line_iff (a b z : ℝ²) (ab : a≠b) :
    z ∈ line[ℝ,a,b] ↔ triple (liftPoint a) (liftPoint b) (liftPoint z)=0 := by
  constructor
  · intro on
    obtain ⟨t,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp on
    rw [← eq]
    simp [triple,liftPoint,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add]
    ring
  · intro zero
    have hz : a 0*(b 1-z 1)-a 1*(b 0-z 0)+(b 0*z 1-b 1*z 0)=0 := by
      simpa [triple,liftPoint] using zero
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    by_cases dx : b 0-a 0=0
    · have dy : b 1-a 1≠0 := by
        intro h
        apply ab
        ext i
        fin_cases i
        · change a 0=b 0
          linarith only [dx]
        · change a 1=b 1
          linarith only [h]
      refine ⟨(z 1-a 1)/(b 1-a 1),?_⟩
      ext i
      fin_cases i
      · change (z 1-a 1)/(b 1-a 1)*(b 0-a 0)+a 0=z 0
        rw [dx,mul_zero,zero_add]
        have bx : b 0=a 0 := sub_eq_zero.mp dx
        rw [bx] at hz
        have eq : (b 1-a 1)*(a 0-z 0)=0 := by nlinarith only [hz]
        exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left dy)
      · change (z 1-a 1)/(b 1-a 1)*(b 1-a 1)+a 1=z 1
        field_simp
        ring
    · refine ⟨(z 0-a 0)/(b 0-a 0),?_⟩
      ext i
      fin_cases i
      · change (z 0-a 0)/(b 0-a 0)*(b 0-a 0)+a 0=z 0
        field_simp
        ring
      · change (z 0-a 0)/(b 0-a 0)*(b 1-a 1)+a 1=z 1
        field_simp
        nlinarith only [hz]

def dot (p q : V) : ℝ := p 0*q 0+p 1*q 1+p 2*q 2

theorem cross_nonzero (a b : ℝ²) (ab : a≠b) : cross (liftPoint a) (liftPoint b)≠0 := by
  intro eq
  have h0 := congrFun eq 0
  have h1 := congrFun eq 1
  apply ab
  ext i
  fin_cases i <;> simp [cross,liftPoint] at h0 h1 ⊢ <;> linarith

theorem dot_cross (a b z : V) : dot (cross a b) z=triple a b z := by
  simp [dot,cross,triple]
  ring

theorem cross_dot_self_left (a b : V) : dot (cross a b) a=0 := by
  rw [dot_cross]
  exact triple_repeat_outer a b

theorem cross_dot_self_right (a b : V) : dot (cross a b) b=0 := by
  rw [dot_cross]
  exact triple_repeat_right a b

theorem dot_transfer (u v z : V) (vn : v≠0) (parallel : cross u v=0) (on : dot v z=0) :
    dot u z=0 := by
  have h0 := congrFun parallel 0
  have h1 := congrFun parallel 1
  have h2 := congrFun parallel 2
  change u 1*v 2-u 2*v 1=0 at h0
  change u 2*v 0-u 0*v 2=0 at h1
  change u 0*v 1-u 1*v 0=0 at h2
  dsimp [dot] at on ⊢
  by_cases v0 : v 0=0
  · by_cases v1 : v 1=0
    · have v2 : v 2≠0 := by
        intro h
        apply vn
        ext i
        fin_cases i <;> assumption
      have h1' : u 0*v 2=0 := by simpa [v0] using h1
      have h0' : u 1*v 2=0 := by simpa [v1] using h0
      have on' : v 2*z 2=0 := by simpa [v0,v1] using on
      have u0 : u 0=0 := (mul_eq_zero.mp h1').resolve_right v2
      have u1 : u 1=0 := (mul_eq_zero.mp h0').resolve_right v2
      have z2 : z 2=0 := (mul_eq_zero.mp on').resolve_left v2
      simp [u0,u1,z2]
    · have eq : v 1*(u 0*z 0+u 1*z 1+u 2*z 2)=0 := by
        linear_combination u 1*on + z 0*h2-z 2*h0
      exact (mul_eq_zero.mp eq).resolve_left v1
  · have eq : v 0*(u 0*z 0+u 1*z 1+u 2*z 2)=0 := by
      linear_combination u 0*on-z 1*h2+z 2*h1
    exact (mul_eq_zero.mp eq).resolve_left v0

theorem pair_lines_equal (a b c d : ℝ²) (ab : a≠b) (cd : c≠d)
    (parallel : cross (cross (liftPoint a) (liftPoint b)) (cross (liftPoint c) (liftPoint d))=0) :
    line[ℝ,a,b]=line[ℝ,c,d] := by
  have c_on : c ∈ line[ℝ,a,b] := by
    apply (mem_line_iff a b c ab).mpr
    rw [← dot_cross]
    exact dot_transfer _ _ _ (cross_nonzero c d cd) parallel (cross_dot_self_left _ _)
  have d_on : d ∈ line[ℝ,a,b] := by
    apply (mem_line_iff a b d ab).mpr
    rw [← dot_cross]
    exact dot_transfer _ _ _ (cross_nonzero c d cd) parallel (cross_dot_self_right _ _)
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne c_on d_on cd).symm

theorem common_dot (u v w : V) (z : ℝ²)
    (hu : dot u (liftPoint z)=0) (hv : dot v (liftPoint z)=0)
    (hw : dot w (liftPoint z)=0) : triple u v w=0 := by
  have uz : u 2= -u 0*z 0-u 1*z 1 := by
    have eq : u 0*z 0+u 1*z 1+u 2=0 := by simpa [dot,liftPoint] using hu
    linarith only [eq]
  have vz : v 2= -v 0*z 0-v 1*z 1 := by
    have eq : v 0*z 0+v 1*z 1+v 2=0 := by simpa [dot,liftPoint] using hv
    linarith only [eq]
  have wz : w 2= -w 0*z 0-w 1*z 1 := by
    have eq : w 0*z 0+w 1*z 1+w 2=0 := by simpa [dot,liftPoint] using hw
    linarith only [eq]
  dsimp [triple]
  rw [uz,vz,wz]
  ring

theorem common_lines (a b c d e f z : ℝ²) (ab : a≠b) (cd : c≠d) (ef : e≠f)
    (on₁ : z ∈ line[ℝ,a,b]) (on₂ : z ∈ line[ℝ,c,d]) (on₃ : z ∈ line[ℝ,e,f]) :
    triple (cross (liftPoint a) (liftPoint b)) (cross (liftPoint c) (liftPoint d))
      (cross (liftPoint e) (liftPoint f))=0 := by
  apply common_dot _ _ _ z
  · rw [dot_cross]
    exact (mem_line_iff a b z ab).mp on₁
  · rw [dot_cross]
    exact (mem_line_iff c d z cd).mp on₂
  · rw [dot_cross]
    exact (mem_line_iff e f z ef).mp on₃

end H2PatchAffineCross

namespace H2PatchRecords

open EuclideanGeometry H2PatchFrame H2PatchOverlap H2PatchAffine

abbrev Label := Fin 5 ⊕ (Fin 4 ⊕ (Fin 8 ⊕ Fin 8))

def rowLabel (i : Fin 5) : Label := .inl i
def columnLabel (j : Fin 4) : Label := .inr (.inl j)
def plusLabel (s : ℤ) : Label := .inr (.inr (.inl ⟨s.toNat % 8,by omega⟩))
def minusLabel (s : ℤ) : Label := .inr (.inr (.inr ⟨(s+3).toNat % 8,by omega⟩))
def plusIndex (i : Fin 5) (j : Fin 4) : ℤ := (i.val:ℤ)+j.val
def minusIndex (i : Fin 5) (j : Fin 4) : ℤ := (i.val:ℤ)-j.val

def labels (i : Fin 5) (j : Fin 4) : Finset Label :=
  {rowLabel i,columnLabel j,plusLabel (plusIndex i j),minusLabel (minusIndex i j)}

theorem labels_card (i : Fin 5) (j : Fin 4) : (labels i j).card=4 := by
  simp [labels,rowLabel,columnLabel,plusLabel,minusLabel]

theorem labels_injective {i i' : Fin 5} {j j' : Fin 4}
    (h : labels i j=labels i' j') : (i,j)=(i',j') := by
  have hi : rowLabel i ∈ labels i' j' := h ▸ (by simp [labels])
  have hj : columnLabel j ∈ labels i' j' := h ▸ (by simp [labels])
  simp only [labels,Finset.mem_insert,Finset.mem_singleton,rowLabel,columnLabel,
    plusLabel,minusLabel,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_or,or_false] at hi hj
  exact Prod.ext hi hj

theorem union_large {i i' : Fin 5} {j j' : Fin 4} (ne : (i,j)≠(i',j')) :
    5 ≤ (labels i j ∪ labels i' j').card := by
  by_contra bad
  have small : (labels i j ∪ labels i' j').card≤4 := by omega
  have first : labels i j ∪ labels i' j'=labels i j :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by simpa [labels_card] using small)).symm
  have second : labels i j ∪ labels i' j'=labels i' j' :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by simpa [labels_card] using small)).symm
  exact ne (labels_injective (first.symm.trans second))

structure Records (T : Finset ℝ²) where
  point : Label → ℝ²
  injective : Function.Injective point
  inside : ∀ i j, ∀ l ∈ labels i j, point l ∈ T
  plus : ∀ i j, point (plusLabel (plusIndex i j)) ∈
    line[ℝ,point (rowLabel i),point (columnLabel j)]
  minus : ∀ i j, point (minusLabel (minusIndex i j)) ∈
    line[ℝ,point (rowLabel i),point (columnLabel j)]

theorem record_line {T : Finset ℝ²} (r : Records T) (i : Fin 5) (j : Fin 4)
    (l : Label) (hl : l∈labels i j) :
    r.point l∈line[ℝ,r.point (rowLabel i),r.point (columnLabel j)] := by
  simp only [labels,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact left_mem_affineSpan_pair ..
  · exact right_mem_affineSpan_pair ..
  · exact r.plus i j
  · exact r.minus i j

theorem cap_line (T U : Finset ℝ²) (cap : NonCollinearFor 5 (T:Set ℝ²))
    (inside : U⊆T) (a b : ℝ²) (on : ∀ p∈U,p∈line[ℝ,a,b]) : U.card≤4 := by
  by_contra! big
  obtain ⟨S,sub,five⟩ := Finset.exists_subset_card_eq (show 5≤U.card from big)
  apply cap (S:Set ℝ²) (Finset.coe_subset.mpr (sub.trans inside)) S.finite_toSet
    (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b-ᵥa,?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (on p (sub hp))
  exact ⟨t,ht.symm⟩

theorem record_lines_distinct {T : Finset ℝ²} (cap : NonCollinearFor 5 (T:Set ℝ²))
    (r : Records T) (i : Fin 5) (j : Fin 4) (i' : Fin 5) (j' : Fin 4)
    (ne : (i,j)≠(i',j')) :
    line[ℝ,r.point (rowLabel i),r.point (columnLabel j)]≠
    line[ℝ,r.point (rowLabel i'),r.point (columnLabel j')] := by
  classical
  intro eq
  let S := labels i j ∪ labels i' j'
  let U := S.image r.point
  have inside : U⊆T := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_union.mp hl with h | h
    · exact r.inside i j l h
    · exact r.inside i' j' l h
  have on : ∀ p∈U,p∈line[ℝ,r.point (rowLabel i),r.point (columnLabel j)] := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_union.mp hl with h | h
    · exact record_line r i j l h
    · rw [eq]
      exact record_line r i' j' l h
  have small := cap_line T U cap inside _ _ on
  have card : U.card=S.card := Finset.card_image_of_injective S r.injective
  have large := union_large ne
  change 5≤S.card at large
  omega

theorem role_ne {T : Finset ℝ²} (r : Records T) (i : Fin 5) (j : Fin 4) :
    r.point (rowLabel i)≠r.point (columnLabel j) := by
  intro eq
  have h:=r.injective eq
  simp [rowLabel,columnLabel] at h

theorem record_distinct {T : Finset ℝ²} (cap : NonCollinearFor 5 (T:Set ℝ²))
    (r : Records T) :
    H2PatchOverlap.Distinct (fun i => liftPoint (r.point (rowLabel i)))
      (fun j => liftPoint (r.point (columnLabel j))) := by
  intro i j i' j' ne parallel
  exact record_lines_distinct cap r i j i' j' ne
    (H2PatchAffineCross.pair_lines_equal _ _ _ _ (role_ne r i j) (role_ne r i' j') parallel)

theorem common_dot_triple (z : ℝ²) (u v w : V)
    (hu : H2PatchAffineCross.dot u (liftPoint z)=0)
    (hv : H2PatchAffineCross.dot v (liftPoint z)=0)
    (hw : H2PatchAffineCross.dot w (liftPoint z)=0) : triple u v w=0 := by
  have last (p : V) (hp : H2PatchAffineCross.dot p (liftPoint z)=0) :
      p 2 = -p 0*z 0-p 1*z 1 := by
    change p 0*z 0+p 1*z 1+p 2*1=0 at hp
    linarith only [hp]
  unfold triple
  rw [last u hu,last v hv,last w hw]
  ring

theorem record_diagonal {T : Finset ℝ²} (r : Records T) :
    H2PatchOverlap.Diagonal (fun i => liftPoint (r.point (rowLabel i)))
      (fun j => liftPoint (r.point (columnLabel j))) := by
  intro sign hs i j i' j' i'' j'' first second
  have on (z : ℝ²) (i : Fin 5) (j : Fin 4)
      (hz : z ∈ line[ℝ,r.point (rowLabel i),r.point (columnLabel j)]) :
      H2PatchAffineCross.dot
        (cross (liftPoint (r.point (rowLabel i))) (liftPoint (r.point (columnLabel j))))
        (liftPoint z)=0 := by
    rw [H2PatchAffineCross.dot_cross]
    exact (H2PatchAffineCross.mem_line_iff _ _ _ (role_ne r i j)).mp hz
  rcases hs with rfl | rfl
  · have first' : plusIndex i j=plusIndex i' j' := by simpa [plusIndex] using first
    have second' : plusIndex i j=plusIndex i'' j'' := by simpa [plusIndex] using second
    apply common_dot_triple (r.point (plusLabel (plusIndex i j)))
    · exact on _ _ _ (r.plus i j)
    · apply on
      rw [first']
      exact r.plus i' j'
    · apply on
      rw [second']
      exact r.plus i'' j''
  · have first' : minusIndex i j=minusIndex i' j' := by
      simpa [minusIndex,sub_eq_add_neg] using first
    have second' : minusIndex i j=minusIndex i'' j'' := by
      simpa [minusIndex,sub_eq_add_neg] using second
    apply common_dot_triple (r.point (minusLabel (minusIndex i j)))
    · exact on _ _ _ (r.minus i j)
    · apply on
      rw [first']
      exact r.minus i' j'
    · apply on
      rw [second']
      exact r.minus i'' j''

/-- Twenty four-dot records in the signed grid pattern force five collinear dots. -/
theorem impossible (T : Finset ℝ²) (cap : NonCollinearFor 5 (T:Set ℝ²))
    (r : Records T) : False := by
  apply signed_grid_impossible T cap (fun i => r.point (rowLabel i))
    (fun i => r.inside i 0 _ (by simp [labels]))
    (fun i i' eq => by simpa [rowLabel] using r.injective eq)
    (fun j => liftPoint (r.point (columnLabel j)))
  · exact record_distinct cap r
  · exact record_diagonal r

end H2PatchRecords

namespace H2PatchSparse

open H2PatchDeterminants H2PatchCovariance H2PatchProjective

theorem extension_determinant (R C : Fin 4 → HPoint) (N : HPoint)
    (distinct : Distinct R C) (diagonal : Diagonal R C)
    (first : det (cross N (C 0)) (cross (R 1) (C 3)) (cross (R 2) (C 2))=0)
    (second : det (cross N (C 3)) (cross (R 1) (C 0)) (cross (R 2) (C 1))=0) :
    det (R 0) (R 1) N=0 := by
  let p := H2PatchPresentation.presentation R C distinct
  obtain ⟨a,c,f,g,d,e,h,k,M,mi,rs,cs,rn,cn,rows,columns⟩ := p
  have chartDistinct : H2PatchCombined.DistinctCells a c f g d e h k := by
    intro i j i' j' ne
    change cross (cross (row a c f g i) (column d e h k j))
      (cross (row a c f g i') (column d e h k j'))≠zero
    rw [rows,rows,columns,columns]
    exact (scaled_intersection_distinct M mi (R i) (C j) (R i') (C j')
      (rs i) (cs j) (rs i') (cs j') (rn i) (cn j) (rn i') (cn j')).mpr
      (distinct i j i' j' ne)
  have chartDiagonal : Diagonals a c f g d e h k := by
    intro s hs i j i' j' i'' j'' eq₁ eq₂
    change det (cross (row a c f g i) (column d e h k j))
      (cross (row a c f g i') (column d e h k j'))
      (cross (row a c f g i'') (column d e h k j''))=0
    rw [rows,rows,rows,columns,columns,columns]
    exact (scaled_intersection_collinearity M mi (R i) (C j) (R i') (C j')
      (R i'') (C j'') (rs i) (cs j) (rs i') (cs j') (rs i'') (cs j'')
      (rn i) (cn j) (rn i') (cn j') (rn i'') (cn j'')).mpr
      (diagonal s hs i j i' j' i'' j'' eq₁ eq₂)
  obtain ⟨cc,dd,aa,ee,kk,gg,ff,hh⟩ :=
    H2PatchCombined.normalised_rigidity a c f g d e h k chartDistinct chartDiagonal
  have extra₀ := (scaled_intersection_collinearity M mi N (C 0) (R 1) (C 3)
    (R 2) (C 2) 1 (cs 0) (rs 1) (cs 3) (rs 2) (cs 2)
    one_ne_zero (cn 0) (rn 1) (cn 3) (rn 2) (cn 2)).mpr first
  have extra₃ := (scaled_intersection_collinearity M mi N (C 3) (R 1) (C 0)
    (R 2) (C 1) 1 (cs 3) (rs 1) (cs 0) (rs 2) (cs 1)
    one_ne_zero (cn 3) (rn 1) (cn 0) (rn 2) (cn 1)).mpr second
  have one_scale (v : HPoint) : scale 1 v=v := by cases v; simp [scale]
  rw [one_scale,← columns,← rows,← columns,← rows,← columns] at extra₀
  rw [one_scale,← columns,← rows,← columns,← rows,← columns] at extra₃
  have ny : (map M N).y=0 := by
    norm_num [column,row,aa,cc,dd,ee,ff,gg,hh,kk,cross,det] at extra₀ extra₃
    linarith
  have chart : det (row a c f g 0) (row a c f g 1) (map M N)=0 := by
    simp [row,det,ny]
  rw [rows,rows] at chart
  have one : map M N=scale 1 (map M N) := (one_scale _).symm
  rw [one,det_scale,det_map] at chart
  have eq := (mul_eq_zero.mp chart).resolve_left (mul_ne_zero (mul_ne_zero (rn 0) (rn 1)) one_ne_zero)
  exact (mul_eq_zero.mp eq).resolve_left mi

def dot (u v : HPoint) : ℝ := u.x*v.x+u.y*v.y+u.z*v.z

theorem five_rows_common (R C : Fin 4 → HPoint) (N : HPoint)
    (distinct : Distinct R C) (diagonal : Diagonal R C)
    (first : det (cross N (C 0)) (cross (R 1) (C 3)) (cross (R 2) (C 2))=0)
    (second : det (cross N (C 3)) (cross (R 1) (C 0)) (cross (R 2) (C 1))=0) :
    ∃ p : HPoint, p≠zero ∧ (∀ i, dot (R i) p=0) ∧ dot N p=0 := by
  have rigidity := projective_rigidity R C distinct diagonal
  have extension := extension_determinant R C N distinct diagonal first second
  have cyclic (u : HPoint) : dot u (cross (R 0) (R 1))=det (R 0) (R 1) u := by
    dsimp [dot,cross,det]
    ring
  have nonzero : cross (R 0) (R 1)≠zero := by
    intro eq
    apply (raw_baseline_determinants R C distinct).1
    have ident : det (R 0) (C 0) (R 1) = -dot (C 0) (cross (R 0) (R 1)) := by
      dsimp [det,dot,cross]
      ring
    rw [ident,eq]
    simp [dot,zero]
  refine ⟨cross (R 0) (R 1),nonzero,?_,?_⟩
  · intro i
    rw [cyclic]
    fin_cases i
    · dsimp [det]; ring
    · dsimp [det]; ring
    · exact rigidity.1
    · exact rigidity.2.1
  · rw [cyclic]
    exact extension

end H2PatchSparse

namespace H2PatchSparseCombinatorics

abbrev Label := Fin 5 ⊕ (Fin 4 ⊕ (Fin 3 ⊕ Fin 3))
def rowLabel (i : Fin 5) : Label := Sum.inl i
def columnLabel (j : Fin 4) : Label := Sum.inr (Sum.inl j)
def plusLabel (s : ℤ) : Label := Sum.inr (Sum.inr (Sum.inl ⟨(s-2).toNat%3,Nat.mod_lt _ (by decide)⟩))
def minusLabel (s : ℤ) : Label := Sum.inr (Sum.inr (Sum.inr ⟨(s+1).toNat%3,Nat.mod_lt _ (by decide)⟩))
def plusIndex (i j : Fin 4) : ℤ := (i:ℤ)+(j:ℤ)
def minusIndex (i j : Fin 4) : ℤ := (i:ℤ)-(j:ℤ)

def labels (i j : Fin 4) : Finset Label :=
  {rowLabel i.castSucc,columnLabel j} ∪
    (if 2≤plusIndex i j ∧ plusIndex i j≤4 then {plusLabel (plusIndex i j)} else ∅) ∪
    (if (-1 : ℤ) ≤ minusIndex i j ∧ minusIndex i j≤1 then {minusLabel (minusIndex i j)} else ∅)

theorem union_large (i j i' j' : Fin 4) (ne : (i,j)≠(i',j')) :
    5≤(labels i j ∪ labels i' j').card := by
  have fact : ∀ i j i' j' : Fin 4, (i,j)≠(i',j') → 5≤(labels i j ∪labels i' j').card := by decide
  exact fact i j i' j' ne

theorem plus_mem (i j : Fin 4) (low : 2≤plusIndex i j) (high : plusIndex i j≤4) :
    plusLabel (plusIndex i j)∈labels i j := by simp [labels,low,high]

theorem minus_mem (i j : Fin 4) (low : (-1 : ℤ) ≤ minusIndex i j) (high : minusIndex i j≤1) :
    minusLabel (minusIndex i j)∈labels i j := by simp [labels,low,high]

theorem plus_range (i j i' j' i'' j'' : Fin 4)
    (ne01 : (i,j)≠(i',j')) (ne02 : (i,j)≠(i'',j'')) (ne12 : (i',j')≠(i'',j''))
    (e1 : plusIndex i j=plusIndex i' j') (e2 : plusIndex i j=plusIndex i'' j'') :
    2≤plusIndex i j ∧ plusIndex i j≤4 := by
  have fact : ∀ i j i' j' i'' j'' : Fin 4,
      (i,j)≠(i',j') → (i,j)≠(i'',j'') → (i',j')≠(i'',j'') →
      plusIndex i j=plusIndex i' j' → plusIndex i j=plusIndex i'' j'' →
      2≤plusIndex i j ∧ plusIndex i j≤4 := by decide
  exact fact i j i' j' i'' j'' ne01 ne02 ne12 e1 e2

theorem minus_range (i j i' j' i'' j'' : Fin 4)
    (ne01 : (i,j)≠(i',j')) (ne02 : (i,j)≠(i'',j'')) (ne12 : (i',j')≠(i'',j''))
    (e1 : minusIndex i j=minusIndex i' j') (e2 : minusIndex i j=minusIndex i'' j'') :
    (-1 : ℤ) ≤ minusIndex i j ∧ minusIndex i j≤1 := by
  have fact : ∀ i j i' j' i'' j'' : Fin 4,
      (i,j)≠(i',j') → (i,j)≠(i'',j'') → (i',j')≠(i'',j'') →
      minusIndex i j=minusIndex i' j' → minusIndex i j=minusIndex i'' j'' →
      (-1 : ℤ) ≤ minusIndex i j ∧ minusIndex i j≤1 := by decide
  exact fact i j i' j' i'' j'' ne01 ne02 ne12 e1 e2

end H2PatchSparseCombinatorics

namespace H2PatchSparseRecords

open EuclideanGeometry H2PatchFrame H2PatchAffine H2PatchMatrixBridge
open H2PatchSparseCombinatorics

structure Records (T : Finset ℝ²) where
  point : Label → ℝ²
  injective : Function.Injective point
  inside : ∀ l, point l∈T
  collinear : ∀ i j, ∀ l∈labels i j,
    point l∈line[ℝ,point (rowLabel i.castSucc),point (columnLabel j)]
  first : point (plusLabel 4)∈line[ℝ,point (rowLabel 4),point (columnLabel 0)]
  second : point (minusLabel 1)∈line[ℝ,point (rowLabel 4),point (columnLabel 3)]

theorem role_ne {T : Finset ℝ²} (r : Records T) (i : Fin 5) (j : Fin 4) :
    r.point (rowLabel i)≠r.point (columnLabel j) := by
  intro eq
  have h:=r.injective eq
  simp [rowLabel,columnLabel] at h

theorem record_lines_distinct {T : Finset ℝ²} (cap : NonCollinearFor 5 (T:Set ℝ²))
    (r : Records T) (i j i' j' : Fin 4) (ne : (i,j)≠(i',j')) :
    line[ℝ,r.point (rowLabel i.castSucc),r.point (columnLabel j)]≠
    line[ℝ,r.point (rowLabel i'.castSucc),r.point (columnLabel j')] := by
  classical
  intro eq
  let S := labels i j ∪ labels i' j'
  let U := S.image r.point
  have inside : U⊆T := by
    intro p hp
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hp
    exact r.inside l
  have on : ∀ p∈U,p∈line[ℝ,r.point (rowLabel i.castSucc),r.point (columnLabel j)] := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_union.mp hl with h | h
    · exact r.collinear i j l h
    · rw [eq]
      exact r.collinear i' j' l h
  have small := H2PatchRecords.cap_line T U cap inside _ _ on
  have card : U.card=S.card := Finset.card_image_of_injective S r.injective
  have large := union_large i j i' j' ne
  change 5≤S.card at large
  omega

theorem record_distinct {T : Finset ℝ²} (cap : NonCollinearFor 5 (T:Set ℝ²))
    (r : Records T) :
    H2PatchOverlap.Distinct (fun i => liftPoint (r.point (rowLabel i.castSucc)))
      (fun j => liftPoint (r.point (columnLabel j))) := by
  intro i j i' j' ne parallel
  exact record_lines_distinct cap r i j i' j' ne
    (H2PatchAffineCross.pair_lines_equal _ _ _ _ (role_ne r i.castSucc j)
      (role_ne r i'.castSucc j') parallel)

theorem record_diagonal {T : Finset ℝ²} (r : Records T) :
    H2PatchOverlap.Diagonal (fun i => liftPoint (r.point (rowLabel i.castSucc)))
      (fun j => liftPoint (r.point (columnLabel j))) := by
  intro sign hs i j i' j' i'' j'' first second
  by_cases same : (i,j)=(i',j')
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact triple_repeat_left .. 
  by_cases same' : (i,j)=(i'',j'')
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same'
    exact triple_repeat_outer ..
  by_cases same'' : (i',j')=(i'',j'')
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same''
    exact triple_repeat_right ..
  rcases hs with rfl | rfl
  · have e1 : plusIndex i j=plusIndex i' j' := by simpa [plusIndex] using first
    have e2 : plusIndex i j=plusIndex i'' j'' := by simpa [plusIndex] using second
    obtain ⟨low,high⟩ := plus_range i j i' j' i'' j'' same same' same'' e1 e2
    apply H2PatchAffineCross.common_lines _ _ _ _ _ _
      (r.point (plusLabel (plusIndex i j)))
      (role_ne r i.castSucc j) (role_ne r i'.castSucc j') (role_ne r i''.castSucc j'')
    · exact r.collinear i j _ (plus_mem i j low high)
    · rw [e1]
      exact r.collinear i' j' _ (plus_mem i' j' (e1 ▸ low) (e1 ▸ high))
    · rw [e2]
      exact r.collinear i'' j'' _ (plus_mem i'' j'' (e2 ▸ low) (e2 ▸ high))
  · have e1 : minusIndex i j=minusIndex i' j' := by simpa [minusIndex,sub_eq_add_neg] using first
    have e2 : minusIndex i j=minusIndex i'' j'' := by simpa [minusIndex,sub_eq_add_neg] using second
    obtain ⟨low,high⟩ := minus_range i j i' j' i'' j'' same same' same'' e1 e2
    apply H2PatchAffineCross.common_lines _ _ _ _ _ _
      (r.point (minusLabel (minusIndex i j)))
      (role_ne r i.castSucc j) (role_ne r i'.castSucc j') (role_ne r i''.castSucc j'')
    · exact r.collinear i j _ (minus_mem i j low high)
    · rw [e1]
      exact r.collinear i' j' _ (minus_mem i' j' (e1 ▸ low) (e1 ▸ high))
    · rw [e2]
      exact r.collinear i'' j'' _ (minus_mem i'' j'' (e2 ▸ low) (e2 ▸ high))

theorem impossible (T : Finset ℝ²) (cap : NonCollinearFor 5 (T:Set ℝ²))
    (r : Records T) : False := by
  let R (i : Fin 4) := fromV (liftPoint (r.point (rowLabel i.castSucc)))
  let C (j : Fin 4) := fromV (liftPoint (r.point (columnLabel j)))
  let N := fromV (liftPoint (r.point (rowLabel 4)))
  have dist : H2PatchProjective.Distinct R C := by
    intro i j i' j' ne
    have h := (not_congr (from_zero_iff _)).mpr (record_distinct cap r i j i' j' ne)
    simpa only [from_cross] using h
  have diag : H2PatchProjective.Diagonal R C := by
    intro s hs i j i' j' i'' j'' e1 e2
    have h := record_diagonal r s hs i j i' j' i'' j'' e1 e2
    simpa only [from_triple,from_cross] using h
  have firstV := H2PatchAffineCross.common_lines
    (r.point (rowLabel 4)) (r.point (columnLabel 0))
    (r.point (rowLabel 1)) (r.point (columnLabel 3))
    (r.point (rowLabel 2)) (r.point (columnLabel 2)) (r.point (plusLabel 4))
    (role_ne r 4 0) (role_ne r 1 3) (role_ne r 2 2) r.first
    (by simpa [plusIndex] using r.collinear 1 3 _ (plus_mem 1 3 (by decide) (by decide)))
    (by simpa [plusIndex] using r.collinear 2 2 _ (plus_mem 2 2 (by decide) (by decide)))
  have secondV := H2PatchAffineCross.common_lines
    (r.point (rowLabel 4)) (r.point (columnLabel 3))
    (r.point (rowLabel 1)) (r.point (columnLabel 0))
    (r.point (rowLabel 2)) (r.point (columnLabel 1)) (r.point (minusLabel 1))
    (role_ne r 4 3) (role_ne r 1 0) (role_ne r 2 1) r.second
    (by simpa [minusIndex] using r.collinear 1 0 _ (minus_mem 1 0 (by decide) (by decide)))
    (by simpa [minusIndex] using r.collinear 2 1 _ (minus_mem 2 1 (by decide) (by decide)))
  obtain ⟨p,nz,on,onN⟩ := H2PatchSparse.five_rows_common R C N dist diag
    (by simpa [R,C,N,from_triple,from_cross] using firstV)
    (by simpa [R,C,N,from_triple,from_cross] using secondV)
  apply H2PatchAffine.no_common T cap (fun i => r.point (rowLabel i))
    (fun i => r.inside _)
    (fun i i' eq => by simpa [rowLabel] using r.injective eq)
  refine ⟨toV p,?_,?_⟩
  · intro eq
    apply nz
    rw [← from_to p,eq]
    rfl
  · exact Fin.lastCases onN on

end H2PatchSparseRecords

#print axioms H2PatchRecords.impossible

#print axioms H2PatchSparseRecords.impossible
