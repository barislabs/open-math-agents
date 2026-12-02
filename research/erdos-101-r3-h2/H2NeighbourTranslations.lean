import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! Translated neighbour incidences in an additive group. Research by AI agents by Baris Ari. -/

namespace H2NeighbourTranslations

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Shifts (b,a) for which the two cross cells (x,b),(a,y) are successful. -/
def shifts (A B : Finset G) (Γ : Finset (G×G)) (p : G×G) : Finset (G×G) :=
  (B×ˢA).filter fun s => (p.1,s.1)∈Γ ∧ (s.2,p.2)∈Γ

/-- An incidence records its shift and the resulting point of C×C.
Different shifts are separate records even when their translates coincide. -/
def incidences (A B C : Finset G) (F : Finset (G×G)) :
    Finset (Σ _ : G×G,G×G) :=
  (B×ˢA).sigma fun s => (C×ˢC).filter fun q => q∈F.image (fun p => p+s)

omit [AddCommGroup G] in
theorem shifts_card (A B : Finset G) (Γ : Finset (G×G)) (p : G×G) :
    (shifts A B Γ p).card=
      (B.filter fun b => (p.1,b)∈Γ).card *
      (A.filter fun a => (a,p.2)∈Γ).card := by
  have eq : shifts A B Γ p =
      (B.filter fun b => (p.1,b)∈Γ) ×ˢ (A.filter fun a => (a,p.2)∈Γ) := by
    ext s
    simp [shifts,and_assoc,and_left_comm,and_comm]
  rw [eq,Finset.card_product]

theorem incidence_count (A B C : Finset G) (F : Finset (G×G)) :
    (incidences A B C F).card=
      ∑ s∈B×ˢA,((C×ˢC).filter fun q => q∈F.image (fun p => p+s)).card :=
  Finset.card_sigma ..

/-- Counting all admissible shifts gives a lower bound on labelled incidences. -/
theorem sum_shifts_le_incidences (A B C : Finset G) (Γ F : Finset (G×G))
    (sums : ∀ p∈Γ,p.1+p.2∈C) :
    (∑ p∈F, (shifts A B Γ p).card) ≤ (incidences A B C F).card := by
  classical
  let domain := F.sigma (shifts A B Γ)
  let translate : (Σ _ : G×G,G×G) → (Σ _ : G×G,G×G) :=
    fun e => ⟨e.2,e.1+e.2⟩
  have injective : Function.Injective translate := by
    rintro ⟨p,s⟩ ⟨q,u⟩ eq
    have hs : s=u := congrArg Sigma.fst eq
    have hp : p+s=q+u := congrArg (fun e : Σ _ : G×G,G×G => e.2) eq
    subst u
    have pq : p=q := add_right_cancel hp
    subst q
    rfl
  have maps : ∀ e∈domain,translate e∈incidences A B C F := by
    rintro ⟨p,s⟩ he
    obtain ⟨hp,hs⟩ := Finset.mem_sigma.mp he
    obtain ⟨hsAB,crosses⟩ := Finset.mem_filter.mp hs
    apply Finset.mem_sigma.mpr
    refine ⟨hsAB,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_product.mpr ⟨sums _ crosses.1,by simpa [translate,add_comm] using sums _ crosses.2⟩
    · exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
  simpa only [domain, Finset.card_sigma] using
    (Finset.card_le_card_of_injOn translate maps injective.injOn)

/-- Minimum cross degrees t give at least t² incidences per chosen original
cell, counted injectively by (shift,translated point). -/
theorem neighbour_translations (A B C : Finset G) (Γ F : Finset (G×G)) (t : ℕ)
    (sub : F⊆Γ)
    (sums : ∀ p∈Γ,p.1+p.2∈C)
    (rows : ∀ p∈Γ,t≤(B.filter fun b => (p.1,b)∈Γ).card)
    (columns : ∀ p∈Γ,t≤(A.filter fun a => (a,p.2)∈Γ).card) :
    t^2*F.card≤(incidences A B C F).card := by
  calc
    _ = ∑ _∈F,t^2 := by simp [mul_comm]
    _ ≤ ∑ p∈F,(shifts A B Γ p).card := Finset.sum_le_sum fun p hp => by
      rw [shifts_card,pow_two]
      exact Nat.mul_le_mul (rows p (sub hp)) (columns p (sub hp))
    _ ≤ _ := sum_shifts_le_incidences A B C Γ F sums

/-- A largest pencil captures the required e/(2n) scale. -/
theorem pigeonhole_weights {ι : Type*} (I : Finset ι) (weight : ι → ℕ)
    (e n : ℕ) (nonempty : I.Nonempty) (few : I.card≤n)
    (half : e≤2*∑ i∈I,weight i) :
    ∃ i∈I, (∀ j∈I,weight j≤weight i) ∧ e≤2*n*weight i := by
  obtain ⟨i,hi,largest⟩ := I.exists_max_image weight nonempty
  refine ⟨i,hi,largest,?_⟩
  have sum : (∑ j∈I,weight j)≤I.card*weight i := calc
    _ ≤ ∑ _∈I,weight i := Finset.sum_le_sum largest
    _ = _ := by simp
  calc
    _ ≤ 2*(I.card*weight i) := half.trans (Nat.mul_le_mul_left 2 sum)
    _ ≤ 2*(n*weight i) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ few)
    _ = _ := by ring

theorem pigeonhole_pencils {ι P : Type*} [DecidableEq P]
    (I : Finset ι) (pencil : ι → Finset P) (e n : ℕ)
    (nonempty : I.Nonempty) (few : I.card≤n)
    (half : e≤2*(I.biUnion pencil).card) :
    ∃ i∈I, (∀ j∈I,(pencil j).card≤(pencil i).card) ∧
      e≤2*n*(pencil i).card := by
  apply pigeonhole_weights I (fun i => (pencil i).card) e n nonempty few
  exact half.trans (Nat.mul_le_mul_left 2 Finset.card_biUnion_le)

/-- Exact integer closing inequality for the 17/9 exponent. -/
theorem exponent_seventeen_ninths (e n k t K : ℕ)
    (pencil : e≤2*n*k) (degree : e≤4*n*t)
    (incidence : (k*t^2)^3≤K*n^8) :
    e^9≤32768*K*n^17 := by
  calc
    _ = e^3*e^6 := by ring
    _ ≤ (2*n*k)^3*(4*n*t)^6 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left pencil 3) (Nat.pow_le_pow_left degree 6)
    _ = 32768*n^9*(k*t^2)^3 := by ring
    _ ≤ 32768*n^9*(K*n^8) := Nat.mul_le_mul_left _ incidence
    _ = _ := by ring

end H2NeighbourTranslations

#print axioms H2NeighbourTranslations.shifts_card
#print axioms H2NeighbourTranslations.incidence_count
#print axioms H2NeighbourTranslations.neighbour_translations
#print axioms H2NeighbourTranslations.pigeonhole_pencils
#print axioms H2NeighbourTranslations.exponent_seventeen_ninths
