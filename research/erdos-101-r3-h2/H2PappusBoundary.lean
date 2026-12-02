import Mathlib
import H2PappusFactor

/-! Finite sharpness certificate at the 2e+1 union boundary.
Eight Pappus triples, with a separate private padding point on each.
The homogeneous identity below uses explicit linear-combination axis data;
no assertion about projective nondegeneracy is hidden in that identity. -/
namespace H2PappusBoundary
open scoped Classical
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def old : Fin 8 → Finset (Fin 17) :=
  ![{0,1,2},{3,4,5},{0,4,6},{3,1,6},
    {0,5,7},{3,2,7},{1,5,8},{4,2,8}]

def block (i : Fin 8) : Finset (Fin 17) := insert ⟨9+i.val,by omega⟩ (old i)
def vertices (J : Finset (Fin 8)) : Finset (Fin 17) := J.biUnion block

theorem old_triples : ∀ i : Fin 8,(old i).card=3 := by decide
theorem four_blocks : ∀ i : Fin 8,(block i).card=4 := by decide
theorem padding_fresh : ∀ i : Fin 8, (⟨9+i.val,by omega⟩:Fin 17)∉old i := by decide
theorem linearity : ∀ i j : Fin 8,i≠j → ((block i)∩(block j)).card≤1 := by decide

/-- All 256 subfamilies, including the empty one, are checked by the kernel. -/
theorem expansion : ∀ J : Finset (Fin 8),J.Nonempty →
    2*J.card+1≤(vertices J).card := by decide

theorem full_union : (vertices Finset.univ).card=17 := by decide
theorem equality_boundary : (vertices Finset.univ).card=
    2*(Finset.univ:Finset (Fin 8)).card+1 := by decide
theorem missing_axis : ∀ i : Fin 8,¬({6,7,8}:Finset (Fin 17))⊆block i := by decide

open H2PatchDeterminants

def lin (s t : ℝ) (p q : HPoint) : HPoint :=
  ⟨s*p.x+t*q.x,s*p.y+t*q.y,s*p.z+t*q.z⟩

def meet (p q r s : HPoint) : HPoint := cross (cross p q) (cross r s)

/-- Homogeneous Pappus identity with arbitrary axis vectors and coefficients.
The two input triples are A,B,sA+tB and a,b,u*a+v*b. -/
theorem pappus_identity (A B a b : HPoint) (s t u v : ℝ) :
    det (meet A b a B)
      (meet A (lin u v a b) a (lin s t A B))
      (meet B (lin u v a b) b (lin s t A B))=0 := by
  exact H2PappusFactor.pappus_identity A B a b s t u v

end H2PappusBoundary
#print axioms H2PappusBoundary.expansion
#print axioms H2PappusBoundary.linearity
#print axioms H2PappusBoundary.pappus_identity

