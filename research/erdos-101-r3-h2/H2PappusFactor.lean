import RealSignedGrid

namespace H2PappusFactor
open H2PatchDeterminants

set_option maxHeartbeats 0

def lin (s t : ℝ) (p q : HPoint) : HPoint :=
  ⟨s*p.x+t*q.x,s*p.y+t*q.y,s*p.z+t*q.z⟩
def meet (p q r s : HPoint) : HPoint := cross (cross p q) (cross r s)

theorem meet_expand (p q r s : HPoint) :
    meet p q r s = lin (det p q s) (-det p q r) r s := by
  change HPoint.mk _ _ _ = HPoint.mk _ _ _
  congr 1 <;> dsimp [meet,cross,lin,det] <;> ring

theorem det_lin₁ (s t : ℝ) (p q r u : HPoint) :
    det (lin s t p q) r u = s*det p r u+t*det q r u := by
  dsimp [lin,det]
  ring

theorem det_lin₂ (s t : ℝ) (p q r u : HPoint) :
    det p (lin s t q r) u = s*det p q u+t*det p r u := by
  dsimp [lin,det]
  ring

theorem det_lin₃ (s t : ℝ) (p q r u : HPoint) :
    det p q (lin s t r u) = s*det p q r+t*det p q u := by
  dsimp [lin,det]
  ring

theorem det_same₁ (p q : HPoint) : det p p q=0 := by dsimp [det]; ring
theorem det_same₂ (p q : HPoint) : det p q p=0 := by dsimp [det]; ring
theorem det_same₃ (p q : HPoint) : det p q q=0 := by dsimp [det]; ring

theorem det_permutations (p q r : HPoint) :
    det q p r = -det p q r ∧ det p r q = -det p q r ∧
    det r q p = -det p q r ∧ det q r p = det p q r ∧
    det r p q = det p q r := by
  dsimp [det]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Pappus via three triple-cross expansions and determinant multilinearity.
Only a polynomial in four scalar brackets reaches the final ring tactic. -/
theorem pappus_identity (A B a b : HPoint) (s t u v : ℝ) :
    det (meet A b a B)
      (meet A (lin u v a b) a (lin s t A B))
      (meet B (lin u v a b) b (lin s t A B))=0 := by
  obtain ⟨_,h₂,h₃,h₄,h₅⟩ := det_permutations A B a
  obtain ⟨h₆,h₇,_,h₉,_⟩ := det_permutations A B b
  obtain ⟨h₁₁,h₁₂,_,_,_⟩ := det_permutations A a b
  obtain ⟨h₁₆,_,_,_,_⟩ := det_permutations B a b
  simp only [meet_expand,det_lin₁,det_lin₂,det_lin₃,
    det_same₁,det_same₂,det_same₃,h₂,h₃,h₄,h₅,h₆,h₇,h₉,
    h₁₁,h₁₂,h₁₆]
  ring

end H2PappusFactor
#print axioms H2PappusFactor.pappus_identity

