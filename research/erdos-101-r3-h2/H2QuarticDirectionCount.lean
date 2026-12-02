import Mathlib
import H2QuarticDifferences

namespace H2QuarticDirectionCount

/-- Four indexed sides cover the right half of a square shell. -/
def direction (q : ℕ) (z : Fin 4 × Fin q) : ℤ × ℤ :=
  if z.1=0 then (q,z.2.val)
  else if z.1=1 then (q,-(z.2.val:ℤ)-1)
  else if z.1=2 then (z.2.val+1,q)
  else (z.2.val+1,-(q:ℤ))

noncomputable def shell (H q : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset ((Fin 4 × Fin q) × Fin (H/q))).image fun z =>
    ((z.2.val+1:ℤ)*(direction q z.1).1,
     (z.2.val+1:ℤ)*(direction q z.1).2)

noncomputable def cover (H Q : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range Q).biUnion fun j => shell H (j+1)

theorem shell_card (H q : ℕ) : (shell H q).card ≤ 4*q*(H/q) := by
  classical
  unfold shell
  exact (Finset.card_image_le).trans_eq (by simp [Fintype.card_prod, Nat.mul_assoc])

theorem cover_card (H Q : ℕ) : (cover H Q).card ≤ 4*H*Q := by
  classical
  unfold cover
  calc
    _ ≤ ∑j ∈ Finset.range Q, (shell H (j+1)).card := Finset.card_biUnion_le
    _ ≤ ∑j ∈ Finset.range Q, 4*H := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ 4*(j+1)*(H/(j+1)) := shell_card H (j+1)
        _ = 4*((j+1)*(H/(j+1))) := by ring
        _ ≤ 4*H := Nat.mul_le_mul_left 4 (by simpa [Nat.mul_comm] using Nat.div_mul_le_self H (j+1))
    _ = 4*H*Q := by simp [Nat.mul_comm]

theorem direction_covers (q a : ℕ) (b : ℤ) (ha : 0<a) (haq : a≤q)
    (hblo : -(q:ℤ)≤b) (hbhi : b≤q)
    (edge : a=q ∨ b=q ∨ b=-(q:ℤ)) :
    ∃z : Fin 4 × Fin q, direction q z=((a:ℤ),b) := by
  by_cases htop : b=(q:ℤ)
  · refine ⟨(2,⟨a-1, by omega⟩), ?_⟩
    change (((a-1:ℕ):ℤ)+1,(q:ℤ))=((a:ℤ),b)
    congr 1 <;> omega
  by_cases hbottom : b=-(q:ℤ)
  · refine ⟨(3,⟨a-1, by omega⟩), ?_⟩
    change (((a-1:ℕ):ℤ)+1,-(q:ℤ))=((a:ℤ),b)
    congr 1 <;> omega
  have haqeq : a=q := by rcases edge with h|h|h <;> simp_all
  subst a
  by_cases hb : 0≤b
  · refine ⟨(0,⟨b.toNat, by omega⟩), ?_⟩
    change ((q:ℤ),(b.toNat:ℤ))=((q:ℤ),b)
    congr 1
    omega
  · refine ⟨(1,⟨(-b-1).toNat, by omega⟩), ?_⟩
    change ((q:ℤ),-(((-b-1).toNat:ℕ):ℤ)-1)=((q:ℤ),b)
    congr 1
    omega
/-- Every integral multiple of a bounded square-shell direction is covered.
No primitive-direction or coprimality hypothesis is needed. -/
theorem mem_cover (H Q q a k : ℕ) (b : ℤ)
    (ha : 0<a) (haq : a≤q) (hblo : -(q:ℤ)≤b) (hbhi : b≤q)
    (edge : a=q ∨ b=q ∨ b=-(q:ℤ)) (hq : q≤Q)
    (hk : 0<k) (hscale : k*q≤H) :
    ((k:ℤ)*a,(k:ℤ)*b) ∈ cover H Q := by
  classical
  have hqpos : 0<q := by omega
  obtain ⟨z,hz⟩ := direction_covers q a b ha haq hblo hbhi edge
  have hkdiv : k≤H/q := (Nat.le_div_iff_mul_le hqpos).mpr hscale
  unfold cover
  apply Finset.mem_biUnion.mpr
  refine ⟨q-1, Finset.mem_range.mpr (by omega), ?_⟩
  have heq : q-1+1=q := by omega
  rw [heq]
  unfold shell
  apply Finset.mem_image.mpr
  refine ⟨(z,⟨k-1,by omega⟩),Finset.mem_univ _,?_⟩
  simp only [hz]
  have heqk : ((k-1:ℕ):ℤ)+1=k := by omega
  simp only [heqk]

/-- Actual finite fibre counting over the explicit displacement cover. -/
theorem record_card (H Q : ℕ) {α : Type*} [DecidableEq α]
    (S : Finset α) (delta : α → ℤ × ℤ)
    (maps : ∀r∈S, delta r∈cover H Q)
    (fibres : ∀d∈cover H Q, (S.filter fun r => delta r=d).card≤3) :
    S.card≤12*H*Q := by
  calc
    S.card = ∑d ∈ cover H Q, (S.filter fun r => delta r=d).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑_d ∈ cover H Q, 3 := Finset.sum_le_sum fibres
    _ = 3*(cover H Q).card := by simp [Nat.mul_comm]
    _ ≤ 3*(4*H*Q) := Nat.mul_le_mul_left 3 (cover_card H Q)
    _ = 12*H*Q := by ring

/-- A record consists of its modular starting coordinate and its integer
    displacement. Quartic difference fibres have at most three records. -/
theorem quartic_record_card (p H Q : ℕ) [Fact p.Prime] (large : 5≤p)
    (S : Finset (ZMod p × (ℤ × ℤ)))
    (maps : ∀r∈S, r.2∈cover H Q)
    (nonzero : ∀r∈S, (r.2.1 : ZMod p)≠0)
    (on_quartic : ∀r∈S, (r.1+(r.2.1 : ZMod p))^4-r.1^4=(r.2.2 : ZMod p)) :
    S.card≤12*H*Q := by
  classical
  apply record_card H Q S Prod.snd maps
  intro d hd
  by_cases empty : (S.filter fun r => r.2=d)=∅
  · simp [empty]
  obtain ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have hrS := (Finset.mem_filter.mp hr).1
  have hrd := (Finset.mem_filter.mp hr).2
  have hn : (d.1 : ZMod p)≠0 := by simpa [hrd] using nonzero r hrS
  calc
    _ ≤ ((Finset.univ : Finset (ZMod p)).filter fun x =>
      (x+(d.1 : ZMod p))^4-x^4=(d.2 : ZMod p)).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro a ha
        obtain ⟨haS,had⟩ := Finset.mem_filter.mp ha
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by simpa [had] using on_quartic a haS⟩
      · intro a ha b hb hab
        apply Prod.ext hab
        exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    _ ≤ 3 := H2QuarticDifferences.fibre_bound p large _ _ hn

#print axioms record_card
#print axioms quartic_record_card
#print axioms cover_card
#print axioms direction_covers
#print axioms mem_cover
end H2QuarticDirectionCount
