import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A five-point cap in a tagged product

The five tags split a product construction into four anchor slices and a middle slice.
If the seed is a five-point cap, its lift is also a cap. Two distinct directions join
anchor pairs with the same midpoint at each middle point. The checked statements concern
the ambient product of real vector spaces, before any projection to the plane.
-/

namespace H2Product

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A nonconstant affine line cannot meet S at five distinct parameters. -/
def Cap (S : Set E) : Prop :=
  ∀ (u v : E) (t : Fin 5 → ℝ), Function.Injective t →
    (∀ i, u + t i • v ∈ S) → v = 0

theorem cap_small (s : Finset E) (hs : s.card < 5) : Cap (s : Set E) := by
  intro u v t inj mem
  by_contra vn
  let f (i : Fin 5) : s := ⟨u + t i • v, mem i⟩
  have hi : Function.Injective f := by
    intro i j eq
    have same : t i • v = t j • v := add_left_cancel (congrArg Subtype.val eq)
    exact inj ((smul_left_injective ℝ vn) same)
  exact (Nat.not_le_of_lt hs) (by simpa using Fintype.card_le_of_injective f hi)

theorem cap_prod {A : Set E} {B : Set F} (a : Cap A) (b : Cap B) : Cap (A ×ˢ B) := by
  intro u v t inj mem
  exact Prod.ext (a u.1 v.1 t inj (fun i => (mem i).1))
    (b u.2 v.2 t inj (fun i => (mem i).2))

def twice (A : Set E) : Set E := {x | (1/2 : ℝ) • x ∈ A}

theorem cap_twice {A : Set E} (h : Cap A) : Cap (twice A) := by
  intro u v t inj mem
  have eq := h ((1/2 : ℝ) • u) ((1/2 : ℝ) • v) t inj (fun i => by
    have hi : (1/2 : ℝ) • (u + t i • v) ∈ A := mem i
    simpa only [smul_add, smul_comm (1/2 : ℝ) (t i)] using hi)
  exact (smul_eq_zero.mp eq).resolve_left (by norm_num)

abbrev Tag := ℝ × ℝ

def tags : Set Tag := {(0,0),(0,1),(2,0),(2,-1),(1,0)}

theorem cap_tags : Cap tags := by
  have h₁ := cap_small ({0,1,2} : Finset ℝ) (by norm_num)
  have h₂ := cap_small ({-1,0,1} : Finset ℝ) (by norm_num)
  have incl : tags ⊆ (({0,1,2} : Finset ℝ) : Set ℝ) ×ˢ (({-1,0,1} : Finset ℝ) : Set ℝ) := by
    intro p hp
    rcases hp with h | h | h | h | h <;> subst p <;> norm_num
  exact fun u v t hi mem => cap_prod h₁ h₂ u v t hi (fun i => incl (mem i))

def slice (A : Set E) (z : Tag) : Set (E × E) :=
  if z.1 = 0 then twice A ×ˢ {0} else if z.1 = 2 then {0} ×ˢ twice A else A ×ˢ A

def lifted (A : Set E) : Set (Tag × (E × E)) := {x | x.1 ∈ tags ∧ x.2 ∈ slice A x.1}

theorem cap_lifted {A : Set E} (h : Cap A) : Cap (lifted A) := by
  classical
  have single : Cap ({0} : Set E) := by simpa using cap_small ({0} : Finset E) (by simp)
  have fibres (z : Tag) : Cap (slice A z) := by
    unfold slice
    split
    · exact cap_prod (cap_twice h) single
    split
    · exact cap_prod single (cap_twice h)
    · exact cap_prod h h
  intro u v t hi mem
  have tag_zero := cap_tags u.1 v.1 t hi (fun i => (mem i).1)
  refine Prod.ext tag_zero (fibres u.1 u.2 v.2 t hi (fun i => ?_))
  have hmem : u.2 + t i • v.2 ∈ slice A (u.1 + t i • v.1) := (mem i).2
  simpa [tag_zero] using hmem

def left (x : E) (j : ℝ) : Tag × (E × E) := ((0,j), (2 • x,0))
def right (y : E) (j : ℝ) : Tag × (E × E) := ((2,-j), (0,2 • y))
def centre (x y : E) : Tag × (E × E) := ((1,0), (x,y))

theorem memberships {A : Set E} {x y : E} (hx : x ∈ A) (hy : y ∈ A) :
    left x 0 ∈ lifted A ∧ left x 1 ∈ lifted A ∧ right y 0 ∈ lifted A ∧
    right y 1 ∈ lifted A ∧ centre x y ∈ lifted A := by
  have halve (a : E) : (1/2 : ℝ) • (2 • a) = a := by
    rw [two_nsmul, ← two_smul ℝ, smul_smul]
    norm_num
  norm_num [left, right, centre, lifted, tags, twice, slice, halve, hx, hy]

omit [Module ℝ E] in
theorem two_midpoints (x y : E) (j : ℝ) :
    left x j + right y j = (2 : ℕ) • centre x y := by
  ext <;> simp [left, right, centre, two_nsmul]

/-- The two joining directions cannot be scalar multiples. -/
theorem distinct_directions (x y : E) (t : ℝ) :
    right y 1 - left x 1 ≠ t • (right y 0 - left x 0) := by
  intro eq
  have h := congrArg (fun p : Tag × (E × E) => p.1.2) eq
  change (-1 : ℝ) - 1 = t * (-0 - 0) at h
  linarith

end H2Product

#print axioms H2Product.cap_lifted
#print axioms H2Product.memberships
#print axioms H2Product.two_midpoints
#print axioms H2Product.distinct_directions
