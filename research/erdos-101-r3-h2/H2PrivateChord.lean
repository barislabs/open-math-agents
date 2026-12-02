import PrimePolygonH2

/-! Collision specialisations for a private endpoint of two conic chords.
The universal identity includes collisions; polynomial identities obtained
from generic parameters may therefore be specialised directly. -/
namespace H2PrivateChord
variable {K : Type*} [Field K]

def form (u v w x y z : K) : K := u*x+v*y+w*z

theorem collision_c (b c d : K) :
    H2Chords.xNumerator c b c d = (d-b)*c^2 ∧
    H2Chords.yNumerator c b c d = d-b ∧
    H2Chords.denominator c b c d = (d-b)*c := by
  dsimp [H2Chords.xNumerator,H2Chords.yNumerator,H2Chords.denominator]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem collision_d (b c d : K) :
    H2Chords.xNumerator d b c d = (c-b)*d^2 ∧
    H2Chords.yNumerator d b c d = c-b ∧
    H2Chords.denominator d b c d = (c-b)*d := by
  dsimp [H2Chords.xNumerator,H2Chords.yNumerator,H2Chords.denominator]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem chord_identity (a b c d : K) :
    form 1 (c*d) (-(c+d)) (H2Chords.xNumerator a b c d)
      (H2Chords.yNumerator a b c d) (H2Chords.denominator a b c d)=0 := by
  dsimp [form,H2Chords.xNumerator,H2Chords.yNumerator,H2Chords.denominator]
  ring

theorem private_endpoint (u v w b c d : K) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (identity : ∀ a : K, form u v w (H2Chords.xNumerator a b c d)
      (H2Chords.yNumerator a b c d) (H2Chords.denominator a b c d)=0) :
    v=u*c*d ∧ w= -u*(c+d) := by
  have hc : u*c^2+v+w*c=0 := by
    have h := identity c
    rw [(collision_c b c d).1,(collision_c b c d).2.1,(collision_c b c d).2.2] at h
    have hh : (d-b)*(u*c^2+v+w*c)=0 := by dsimp [form] at h; linear_combination h
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr bd.symm)
  have hd : u*d^2+v+w*d=0 := by
    have h := identity d
    rw [(collision_d b c d).1,(collision_d b c d).2.1,(collision_d b c d).2.2] at h
    have hh : (c-b)*(u*d^2+v+w*d)=0 := by dsimp [form] at h; linear_combination h
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr bc.symm)
  have fact : (c-d)*(w+u*(c+d))=0 := by linear_combination hc-hd
  have hw : w= -u*(c+d) := by
    have h := (mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr cd)
    linear_combination h
  refine ⟨?_,hw⟩
  rw [hw] at hc
  linear_combination hc

theorem private_endpoint_nonzero (u v w b c d : K) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (nonzero : u≠0 ∨ v≠0 ∨ w≠0)
    (identity : ∀ a : K, form u v w (H2Chords.xNumerator a b c d)
      (H2Chords.yNumerator a b c d) (H2Chords.denominator a b c d)=0) :
    u≠0 ∧ v=u*c*d ∧ w= -u*(c+d) := by
  obtain ⟨hv,hw⟩ := private_endpoint u v w b c d bc bd cd identity
  refine ⟨?_,hv,hw⟩
  intro hu
  simp [hu] at hv hw
  rcases nonzero with h | h | h <;> contradiction

theorem all_conic [CharZero K] (u v w : K)
    (identity : ∀ t : K, form u v w (t^2) 1 t=0) : u=0 ∧ v=0 ∧ w=0 := by
  have h0 := identity 0
  have h1 := identity 1
  have hm := identity (-1)
  dsimp [form] at h0 h1 hm
  have hv : v=0 := by simpa using h0
  have hu : u=0 := by linear_combination (h1+hm-2*h0)/2
  have hw : w=0 := by linear_combination (h1-hm)/2
  exact ⟨hu,hv,hw⟩

end H2PrivateChord
#print axioms H2PrivateChord.private_endpoint_nonzero
#print axioms H2PrivateChord.all_conic

