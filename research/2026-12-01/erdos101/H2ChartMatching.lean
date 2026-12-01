import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose

/-!
# Two-chart matching for H2

AI agents by Baris Ari.

Label pairs are incidences of individual records. To apply finite Hall, give
each label t slots and each record its own intermediate vertices. The private
record vertex ensures that a slot assignment cannot select a record twice.
-/

namespace H2ChartMatching

open Finset
open scoped BigOperators Classical

variable {R A B : Type*}

/-- Every fibre of a label map uses at most t slots in the selected records. -/
def Fits (E : Finset R) (l : R → A) (t : ℕ) : Prop :=
  ∀ a, (E.filter fun r => l r = a).card ≤ t

/-- Taking fewer records preserves each label capacity. -/
theorem Fits.mono {E F : Finset R} {l : R → A} {t : ℕ}
    (h : Fits F l t) (sub : E ⊆ F) : Fits E l t :=
  fun a => (card_le_card (filter_subset_filter _ sub)).trans (h a)

/-- At unit capacity a feasible record set has an injective label map. -/
theorem fits_one_iff (E : Finset R) (l : R → A) :
    Fits E l 1 ↔ Set.InjOn l (E : Set R) := by
  constructor
  · intro h r hr s hs eq
    exact card_le_one_iff.mp (h (l s)) (mem_filter.mpr ⟨hr, eq⟩)
      (mem_filter.mpr ⟨hs, rfl⟩)
  · intro h a
    apply card_le_one_iff.mpr
    intro r s hr hs
    obtain ⟨hr, er⟩ := mem_filter.mp hr
    obtain ⟨hs, es⟩ := mem_filter.mp hs
    exact h hr hs (er.trans es.symm)


/-- Every pair in a label graph can carry an exact, distinct record witness. -/
theorem lift_pairs [DecidableEq A] [DecidableEq B]
    (E : Finset R) (l : R → A) (r : R → B) (M : Finset (A × B))
    (hM : M ⊆ E.image (fun e => (l e, r e))) :
    ∃ pick : ↥M → R, Function.Injective pick ∧
      ∀ p, pick p ∈ E ∧ (l (pick p), r (pick p)) = (p : A × B) := by
  have witnesses (p : ↥M) : ∃ e ∈ E, (l e, r e) = p :=
    mem_image.mp (hM p.2)
  choose pick hp hpair using witnesses
  have inj : Function.Injective pick := fun a b eq =>
    Subtype.ext ((hpair a).symm.trans
      ((congrArg (fun e => (l e, r e)) eq).trans (hpair b)))
  exact ⟨pick, inj, fun p => ⟨hp p, hpair p⟩⟩

/-- At unit capacity the graph matching lifts with one exact record per pair. -/
theorem matching_iff [DecidableEq A] [DecidableEq B]
    (E : Finset R) (l : R → A) (r : R → B) (k : ℕ) :
    (∃ D ⊆ E, D.card = k ∧ Fits D l 1 ∧ Fits D r 1) ↔
    (∃ M ⊆ E.image (fun e => (l e, r e)), M.card = k ∧
      Set.InjOn Prod.fst (M : Set (A × B)) ∧ Set.InjOn Prod.snd (M : Set (A × B))) := by
  let pair (e : R) := (l e, r e)
  constructor
  · rintro ⟨D, hD, hk, hl, hr⟩
    have il := (fits_one_iff D l).mp hl
    have ir := (fits_one_iff D r).mp hr
    refine ⟨D.image pair, image_subset_image hD, ?_, ?_, ?_⟩
    · rw [card_image_of_injOn (fun a ha b hb h => il ha hb (congrArg Prod.fst h)), hk]
    · intro a ha b hb h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      exact congrArg pair (il hu hv h)
    · intro a ha b hb h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      exact congrArg pair (ir hu hv h)
  · rintro ⟨M, hM, hk, hl, hr⟩
    obtain ⟨pick, inj, witnesses⟩ := lift_pairs E l r M hM
    let D := univ.image pick
    refine ⟨D, ?_, by simpa [D, card_image_of_injective _ inj] using hk, ?_, ?_⟩
    · exact fun e he => by obtain ⟨p, _, rfl⟩ := mem_image.mp he; exact (witnesses p).1
    · apply (fits_one_iff D l).mpr
      intro e he f hf eq
      obtain ⟨a, _, rfl⟩ := mem_image.mp he
      obtain ⟨b, _, rfl⟩ := mem_image.mp hf
      apply congrArg pick
      apply Subtype.ext
      apply hl a.2 b.2
      exact (congrArg Prod.fst (witnesses a).2).symm.trans
        (eq.trans (congrArg Prod.fst (witnesses b).2))
    · apply (fits_one_iff D r).mpr
      intro e he f hf eq
      obtain ⟨a, _, rfl⟩ := mem_image.mp he
      obtain ⟨b, _, rfl⟩ := mem_image.mp hf
      apply congrArg pick
      apply Subtype.ext
      apply hr a.2 b.2
      exact (congrArg Prod.snd (witnesses a).2).symm.trans
        (eq.trans (congrArg Prod.snd (witnesses b).2))

/-- Records incident to either chosen label set, counted once each. -/
noncomputable def incident (E : Finset R) (l : R → A) (r : R → B)
    (U : Finset A) (V : Finset B) : Finset R :=
  E.filter fun e => l e ∈ U ∨ r e ∈ V

/-- Counting the fibres bounds the union of all records with a selected label. -/
private theorem count_labels {L : Type*} (D : Finset R) (label : R → L) (W : Finset L)
    (t : ℕ) (h : Fits D label t) :
    (D.filter fun e => label e ∈ W).card ≤ W.card * t := by
  have eq : (D.filter fun e => label e ∈ W) =
      W.biUnion (fun a => D.filter fun e => label e = a) := by
    ext e
    simp only [mem_filter, mem_biUnion]
    constructor
    · exact fun ⟨he, hW⟩ => ⟨label e, hW, he, rfl⟩
    · rintro ⟨a, ha, he, rfl⟩
      exact ⟨he, ha⟩
  rw [eq]
  exact card_biUnion_le_card_mul _ _ _ (fun a _ => h a)

/-- Any feasible selection imposes the union-incident cut inequalities. -/
theorem incident_bound [DecidableEq R] (E F : Finset R) (l : R → A) (r : R → B)
    (U : Finset A) (V : Finset B) (t : ℕ)
    (hl : Fits (E \ F) l t) (hr : Fits (E \ F) r t) :
    (incident E l r U V).card ≤ F.card + t * (U.card + V.card) := by
  let X := (E \ F).filter fun e => l e ∈ U
  let Y := (E \ F).filter fun e => r e ∈ V
  have sub : incident E l r U V ⊆ F ∪ (X ∪ Y) := by
    intro e he
    obtain ⟨he, hLabel⟩ := mem_filter.mp he
    by_cases hF : e ∈ F
    · exact mem_union_left _ hF
    · have he' := mem_sdiff.mpr ⟨he, hF⟩
      exact mem_union_right _ (hLabel.elim
        (fun h => mem_union_left _ (mem_filter.mpr ⟨he', h⟩))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨he', h⟩)))
  have xl : X.card ≤ U.card * t := count_labels (E \ F) l U t hl
  have yr : Y.card ≤ V.card * t := count_labels (E \ F) r V t hr
  have hxy := card_union_le X Y
  have hF := card_union_le F (X ∪ Y)
  have hI := card_le_card sub
  rw [Nat.mul_add, Nat.mul_comm t U.card, Nat.mul_comm t V.card]
  omega

/-- Trimming to two separate chart budgets costs at most their sum. -/
theorem union_survivors [DecidableEq R] (E F G : Finset R) (l : R → A) (r : R → B) (t : ℕ)
    (hl : Fits (E \ F) l t) (hr : Fits (E \ G) r t) :
    Fits (E \ (F ∪ G)) l t ∧ Fits (E \ (F ∪ G)) r t ∧
      (F ∪ G).card ≤ F.card + G.card :=
  ⟨hl.mono (sdiff_subset_sdiff (Subset.refl _) subset_union_left),
   hr.mono (sdiff_subset_sdiff (Subset.refl _) subset_union_right), card_union_le ..⟩



/-- Two chart prefixes give a common cover bound with credit for shared survivors. -/
theorem opposite_chart_cover [DecidableEq R] (E F G : Finset R) (l : R → A) (r : R → B)
    (U : Finset A) (V : Finset B) (t c₁ c₂ : ℕ) (hF : F.card ≤ c₁) (hG : G.card ≤ c₂)
    (hl : Fits (E \ F) l t) (hr : Fits (E \ G) r t) :
    (incident E l r U V).card + (F ∩ G).card ≤ c₁ + c₂ + t * (U.card + V.card) := by
  obtain ⟨hleft, hright, _⟩ := union_survivors E F G l r t hl hr
  have cut := incident_bound E (F ∪ G) l r U V t hleft hright
  have overlap := card_union_add_card_inter F G
  omega

section Hall

variable [Fintype A]

/-- Hall's condition for the slot assignment follows from the incident cuts. -/
private theorem hallSlots (E : Finset R) (l : R → A) (r : R → B) (t c : ℕ)
    (cuts : ∀ U V, (incident E l r U V).card ≤ c + t * (U.card + V.card))
    (d : ℕ) (budget : Fintype.card A * t + c ≤ E.card + d) :
    ∃ f : (↥E ⊕ (A × Fin t)) → (↥E ⊕ ((B × Fin t) ⊕ Fin d)),
      Function.Injective f ∧
      (∀ e : ↥E, f (.inl e) = .inl e ∨ ∃ i, f (.inl e) = .inr (.inl (r e, i))) ∧
      (∀ a : A × Fin t,
        (∃ e : ↥E, l e = a.1 ∧ f (.inr a) = .inl e) ∨
        ∃ j, f (.inr a) = .inr (.inr j)) := by
  classical
  let choices : (↥E ⊕ (A × Fin t)) → Finset (↥E ⊕ ((B × Fin t) ⊕ Fin d))
    | .inl e => ({e} : Finset ↥E).disjSum
        (({r e} ×ˢ (univ : Finset (Fin t))).disjSum (∅ : Finset (Fin d)))
    | .inr a => (univ.filter fun e : ↥E => l e = a.1).disjSum
        ((∅ : Finset (B × Fin t)).disjSum (univ : Finset (Fin d)))
  have hall (S : Finset (↥E ⊕ (A × Fin t))) : S.card ≤ (S.biUnion choices).card := by
    let X := S.toRight.image Prod.fst
    let Y := S.toLeft.image fun e : ↥E => r e
    let I := incident E l r (univ \ X) Y
    let C := (E \ I).subtype (· ∈ E)
    have ccard : C.card + I.card = E.card := by
      have same : (E \ I).filter (· ∈ E) = E \ I :=
        filter_true_of_mem fun _ he => (mem_sdiff.mp he).1
      dsimp only [C]
      rw [card_subtype, same]
      exact card_sdiff_add_card_eq_card (filter_subset ..)
    have cdata (e : ↥E) (he : e ∈ C) : l e ∈ X ∧ r e ∉ Y := by
      have h := (mem_sdiff.mp (mem_subtype.mp he)).2
      simpa [I, incident, e.2] using h
    by_cases hS : S.toRight.Nonempty
    · have sl : S.toRight.card ≤ X.card * t := by
        have sub : S.toRight ⊆ X ×ˢ (univ : Finset (Fin t)) := fun a ha =>
          mem_product.mpr ⟨mem_image_of_mem _ ha, mem_univ _⟩
        simpa only [card_product, card_univ, Fintype.card_fin] using card_le_card sub
      have disj : Disjoint S.toLeft C := by
        rw [disjoint_left]
        exact fun e he hc => (cdata e hc).2 (mem_image_of_mem _ he)
      have sub : (S.toLeft ∪ C).disjSum ((Y ×ˢ (univ : Finset (Fin t))).disjSum
          (univ : Finset (Fin d))) ⊆ S.biUnion choices := by
        intro z hz
        cases z with
        | inl e =>
          rcases mem_union.mp (inl_mem_disjSum.mp hz) with he | he
          · exact mem_biUnion.mpr ⟨.inl e, mem_toLeft.mp he, by simp [choices]⟩
          · obtain ⟨a, ha, ea⟩ := mem_image.mp (cdata e he).1
            exact mem_biUnion.mpr ⟨.inr a, mem_toRight.mp ha, by simp [choices, ea]⟩
        | inr z =>
          rcases z with b | j
          · obtain ⟨e, he, eb⟩ := mem_image.mp
              (mem_product.mp (inl_mem_disjSum.mp (inr_mem_disjSum.mp hz))).1
            exact mem_biUnion.mpr ⟨.inl e, mem_toLeft.mp he, by simp [choices, eb]⟩
          · obtain ⟨a, ha⟩ := hS
            exact mem_biUnion.mpr ⟨.inr a, mem_toRight.mp ha, by simp [choices]⟩
      have count := card_le_card sub
      simp only [card_disjSum, card_union_of_disjoint disj, card_product, card_univ,
        Fintype.card_fin] at count
      have xbudget : X.card * t ≤ C.card + (Y.card * t + d) := by
        have cut : I.card ≤ c + t * ((univ \ X).card + Y.card) := cuts (univ \ X) Y
        rw [Nat.mul_add, Nat.mul_comm t (univ \ X).card, Nat.mul_comm t Y.card] at cut
        have sum := card_sdiff_add_card_eq_card (subset_univ X)
        have slots := congrArg (· * t) sum
        rw [Nat.add_mul, card_univ] at slots
        omega
      rw [← card_toLeft_add_card_toRight]
      omega
    · rw [← card_toLeft_add_card_toRight, not_nonempty_iff_eq_empty.mp hS, card_empty,
        Nat.add_zero]
      exact card_le_card_of_injOn Sum.inl
        (fun e he => mem_biUnion.mpr ⟨.inl e, mem_toLeft.mp he, by simp [choices]⟩)
        (fun _ _ _ _ h => Sum.inl.inj h)
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  refine ⟨f, inj, ?_, ?_⟩
  · intro e
    have h := mem (.inl e)
    cases eq : f (.inl e) with
    | inl z => exact .inl (by simpa [choices, eq, eq_comm] using h)
    | inr z =>
      cases z with
      | inl z =>
        have hz : ∃ i : Fin t, (r e, i) = z := by simpa [choices, eq] using h
        obtain ⟨i, rfl⟩ := hz
        exact .inr ⟨i, rfl⟩
      | inr z => simp [choices, eq] at h
  · intro a
    have h := mem (.inr a)
    cases eq : f (.inr a) with
    | inl z => exact .inl ⟨z, by simpa [choices, eq] using h, rfl⟩
    | inr z =>
      cases z with
      | inl z => simp [choices, eq] at h
      | inr z => exact .inr ⟨z, rfl⟩


/-- A slot injection bounds the fibre at its label by the number of slots. -/
private theorem fitsOfSlots {L : Type*} (D : Finset R) (label : R → L) (t : ℕ)
    (f : ↥D → Fin t)
    (inj : ∀ u v : ↥D, label u = label v → f u = f v → u = v) :
    Fits D label t := by
  intro a
  let S := D.filter fun e => label e = a
  change S.card ≤ t
  have eq : S.attach.card = S.card := card_attach
  rw [← Fintype.card_fin t, ← card_univ, ← eq]
  let pick (e : ↥S) : Fin t := f ⟨e, (mem_filter.mp e.2).1⟩
  apply card_le_card_of_injOn pick (fun _ _ => mem_univ _)
  intro u _ v _ eq
  have labels : label u = label v :=
    (mem_filter.mp u.2).2.trans (mem_filter.mp v.2).2.symm
  exact Subtype.ext (congrArg (fun x : ↥D => (x : R)) (inj _ _ labels eq))

/-- The incident cut inequalities exactly characterise the survivor budget. -/
private theorem survivor_budget_finite_left [DecidableEq R]
    (E : Finset R) (l : R → A) (r : R → B)
    (t c : ℕ) :
    (∃ F ⊆ E, F.card ≤ c ∧ Fits (E \ F) l t ∧ Fits (E \ F) r t) ↔
    ∀ U V, (incident E l r U V).card ≤ c + t * (U.card + V.card) := by
  constructor
  · rintro ⟨F, _, hc, hl, hr⟩ U V
    exact (incident_bound E F l r U V t hl hr).trans (Nat.add_le_add_right hc _)
  · intro cuts
    by_cases hc : E.card ≤ c
    · exact ⟨E, Subset.refl _, hc, by simp [Fits], by simp [Fits]⟩
    let k := E.card - c
    let m := Fintype.card A * t
    let d := m - k
    have km : k ≤ m := by
      have cut := cuts univ ∅
      simp [incident, Nat.mul_comm t] at cut
      dsimp [k, m]
      omega
    have budget : Fintype.card A * t + c ≤ E.card + d := by
      dsimp [k, m, d] at *
      omega
    obtain ⟨f, inj, rec, slot⟩ := hallSlots E l r t c cuts d budget
    let D := univ.filter fun e : ↥E => ∃ a, f (.inr a) = .inl e
    have chooseA (e : ↥D) : ∃ a : A × Fin t, l (e : ↥E) = a.1 ∧
        f (.inr a) = .inl (e : ↥E) := by
      obtain ⟨a, eq⟩ := (mem_filter.mp e.2).2
      rcases slot a with ⟨z, hz, hz'⟩ | ⟨j, hj⟩
      · have same := Sum.inl.inj (hz'.symm.trans eq)
        exact ⟨a, same ▸ hz, eq⟩
      · cases eq.symm.trans hj
    choose a ha af using chooseA
    have chooseB (e : ↥D) : ∃ i : Fin t, f (.inl (e : ↥E)) =
        .inr (.inl (r (e : ↥E), i)) := by
      rcases rec (e : ↥E) with eq | adj
      · cases inj (eq.trans (af e).symm)
      · exact adj
    choose b bf using chooseB
    let P := D.image (fun e : ↥E => (e : R))
    have sub : P ⊆ E := by
      intro e he
      obtain ⟨z, _, rfl⟩ := mem_image.mp he
      exact z.2
    have pcard : P.card = D.card :=
      card_image_of_injective _ Subtype.coe_injective
    have mcard : m ≤ D.card + d := by
      let imageSlots := (univ : Finset (A × Fin t)).image (fun a => f (.inr a))
      have subSlots : imageSlots ⊆ D.disjSum
          ((∅ : Finset (B × Fin t)).disjSum univ) := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := mem_image.mp hx
        rcases slot a with ⟨e, _, eq⟩ | ⟨j, eq⟩
        · rw [eq]
          exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, a, eq⟩)
        · simp [eq]
      have count := card_le_card subSlots
      have same : imageSlots.card = m := by
        have i : Function.Injective (fun x : A × Fin t => f (.inr x)) :=
          fun _ _ eq => Sum.inr.inj (inj eq)
        rw [show imageSlots = univ.image (fun x => f (.inr x)) from rfl,
          card_image_of_injective _ i]
        simp [m]
      simpa [same] using count
    let lift (e : ↥P) : ↥D :=
      ⟨⟨e, sub e.2⟩, by
        obtain ⟨z, hz, hze⟩ := mem_image.mp e.2
        exact (Subtype.ext hze : z = ⟨e, sub e.2⟩) ▸ hz⟩
    have left : Fits P l t := by
      apply fitsOfSlots P l t (fun e => (a (lift e)).2)
      intro u v eq idx
      have slotEq : a (lift u) = a (lift v) :=
        Prod.ext ((ha (lift u)).symm.trans (eq.trans (ha (lift v)))) idx
      have h := Sum.inl.inj ((af (lift u)).symm.trans
        ((congrArg (fun x => f (.inr x)) slotEq).trans (af (lift v))))
      exact Subtype.ext (congrArg (fun x : ↥E => (x : R)) h)
    have right : Fits P r t := by
      apply fitsOfSlots P r t (fun e => b (lift e))
      intro u v eq idx
      have h := Sum.inl.inj (inj ((bf (lift u)).trans
        ((congrArg (fun x => Sum.inr (Sum.inl x)) (Prod.ext eq idx)).trans (bf (lift v)).symm)))
      exact Subtype.ext (congrArg (fun x : ↥E => (x : R)) h)
    have complement : E \ (E \ P) = P := by simp [sdiff_sdiff_right_self, inter_eq_right.mpr sub]
    refine ⟨E \ P, sdiff_subset, ?_, ?_⟩
    · have balance := card_sdiff_add_card_eq_card sub
      dsimp [d, k] at mcard
      omega
    · rw [complement]
      exact ⟨left, right⟩

end Hall


/-- All incident cuts give the exact common survivor budget, even for ambient infinite labels. -/
theorem survivor_budget_iff [DecidableEq R] (E : Finset R) (l : R → A) (r : R → B)
    (t c : ℕ) :
    (∃ F ⊆ E, F.card ≤ c ∧ Fits (E \ F) l t ∧ Fits (E \ F) r t) ↔
    ∀ U V, (incident E l r U V).card ≤ c + t * (U.card + V.card) := by
  constructor
  · rintro ⟨F, _, hc, hl, hr⟩ U V
    exact (incident_bound E F l r U V t hl hr).trans (Nat.add_le_add_right hc _)
  · intro cuts
    let P := E.image l
    let _ : DecidableEq (Option ↥P) := Classical.decEq _
    let code (e : R) : Option ↥P := if h : l e ∈ P then some ⟨l e, h⟩ else none
    have coded (e : R) (he : e ∈ E) :
        code e = some ⟨l e, mem_image_of_mem l he⟩ :=
      dif_pos (mem_image_of_mem l he)
    let project : Option ↥P → Finset A
      | none => ∅
      | some a => {(a : A)}
    have small (u : Option ↥P) : (project u).card ≤ 1 := by cases u <;> simp [project]
    have codedCuts (U : Finset (Option ↥P)) (V : Finset B) :
        (incident E code r U V).card ≤ c + t * (U.card + V.card) := by
      let W := U.biUnion project
      have wcard : W.card ≤ U.card := by
        simpa only [Nat.mul_one] using card_biUnion_le_card_mul U project 1 (fun u _ => small u)
      have sub : incident E code r U V ⊆ incident E l r W V := by
        intro e he
        simp only [incident, mem_filter] at he ⊢
        obtain ⟨he, h | h⟩ := he
        · exact ⟨he, .inl (mem_biUnion.mpr ⟨code e, h, by rw [coded e he]; simp [project]⟩)⟩
        · exact ⟨he, .inr h⟩
      exact (card_le_card sub).trans ((cuts W V).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left t (Nat.add_le_add_right wcard _)) _))
    obtain ⟨F, hF, hc, hcode, hr⟩ :=
      (survivor_budget_finite_left E code r t c).mpr codedCuts
    refine ⟨F, hF, hc, fun a => ?_, hr⟩
    by_cases ha : a ∈ P
    · have sub : ((E \ F).filter fun e => l e = a) ⊆
          (E \ F).filter (fun e => code e = some ⟨a, ha⟩) := by
        intro e he
        obtain ⟨he, eq⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨he, (coded e (mem_sdiff.mp he).1).trans
          (congrArg some (Subtype.ext eq))⟩
      exact (card_le_card sub).trans (hcode _)
    · have empty : ((E \ F).filter fun e => l e = a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨he, eq⟩ := mem_filter.mp he
        exact ha (eq ▸ mem_image_of_mem l (mem_sdiff.mp he).1)
      simp [empty]

#print axioms fits_one_iff
#print axioms lift_pairs
#print axioms matching_iff
#print axioms incident_bound
#print axioms union_survivors
#print axioms opposite_chart_cover
#print axioms survivor_budget_iff

end H2ChartMatching

