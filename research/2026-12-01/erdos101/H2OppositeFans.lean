import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Opposite outer roles do not share a fan deletion

AI agents by Baris Ari.

Four chords join two points on each of the rails at `0` and `5`. The off-diagonal
chords meet on the interior rail at `2`. The diagonal chords meet on the exterior
rail at `-10`, which becomes interior after a projective cut at `1`. The two
disjoint pairs of chords each require a survivor in a simultaneous prefix, but
the one-step prefix has capacity one. All ten points satisfy the real cap four.
-/

namespace H2OppositeFans

open EuclideanGeometry
open scoped Classical

abbrev Record := Fin 2 × Fin 2
abbrev Dot := ℤ × ℤ

/-- The four rails, in their ordinary affine order. -/
def rails : Finset ℤ := {-10, 0, 2, 5}

/-- The same ten points are used in both charts. -/
def dots : Finset Dot :=
  {(-10, -30), (-10, 0), (-10, 30), (0, 0), (0, 10),
    (2, 0), (2, 6), (2, 12), (5, 0), (5, 15)}

/-- Height of the chord from row `i` to column `j` at abscissa `x`. -/
def height (e : Record) (x : ℤ) : ℤ :=
  10 * (e.1.val : ℤ) + (3 * (e.2.val : ℤ) - 2 * (e.1.val : ℤ)) * x

/-- Embed the integer drawing into the Euclidean plane. -/
def point (p : Dot) : ℝ² := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

private theorem point_zero (p : Dot) : point p 0 = (p.1 : ℝ) := rfl
private theorem point_one (p : Dot) : point p 1 = (p.2 : ℝ) := rfl

/-- Distinct integer dots give distinct Euclidean points. -/
theorem point_injective : Function.Injective point := by
  intro p q eq
  have hx := congrArg (fun z : ℝ² => z 0) eq
  have hy := congrArg (fun z : ℝ² => z 1) eq
  rw [point_zero, point_zero] at hx
  rw [point_one, point_one] at hy
  exact Prod.ext (Int.cast_inj.mp hx) (Int.cast_inj.mp hy)

/-- The labelled Euclidean point set. -/
noncomputable def drawing : Finset ℝ² := dots.image point

/-- The example has ten distinct points. -/
theorem drawing_card : drawing.card = 10 := by
  rw [drawing, Finset.card_image_of_injective _ point_injective]
  decide

/-- Each rail has at most three points. -/
private theorem rail_capacity : ∀ x ∈ rails, (dots.filter (fun p => p.1 = x)).card ≤ 3 := by
  decide

/-- Every dot lies on one of the four rails. -/
private theorem dots_on_rails : dots.image Prod.fst = rails := by decide

/-- Any nontrivial real affine equation meets the drawing at most four times. -/
theorem covector_cap (a b c : ℝ) (normal : a ≠ 0 ∨ b ≠ 0) :
    (drawing.filter (fun p => a * p 0 + b * p 1 = c)).card ≤ 4 := by
  let D := dots.filter (fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ) = c)
  have eq : drawing.filter (fun p => a * p 0 + b * p 1 = c) = D.image point := by
    ext p
    simp only [drawing, D, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hc⟩
      exact ⟨q, ⟨hq, by simpa only [point_zero, point_one] using hc⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hc⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, by simpa only [point_zero, point_one] using hc⟩
  rw [eq, Finset.card_image_of_injective _ point_injective]
  have xRail {p : Dot} (hp : p ∈ dots) : p.1 ∈ rails :=
    dots_on_rails ▸ Finset.mem_image_of_mem Prod.fst hp
  by_cases hb : b = 0
  · by_cases hn : D.Nonempty
    · obtain ⟨p, hp⟩ := hn
      have ha := normal.resolve_right (not_not_intro hb)
      have eqX (q : Dot) (hq : q ∈ D) : q.1 = p.1 := by
        have hq' := (Finset.mem_filter.mp hq).2
        have hp' := (Finset.mem_filter.mp hp).2
        simp only [hb, zero_mul, add_zero] at hp' hq'
        exact Int.cast_inj.mp (mul_left_cancel₀ ha (hq'.trans hp'.symm))
      have sub : D ⊆ dots.filter (fun q => q.1 = p.1) := fun q hq =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, eqX q hq⟩
      exact (Finset.card_le_card sub).trans
        ((rail_capacity _ (xRail (Finset.mem_filter.mp hp).1)).trans (by decide))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  · have cap : D.card ≤ rails.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · exact fun _ hp => xRail (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
      · intro p hp q hq hx
        have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
        have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
        have hy : b * (p.2 : ℝ) = b * (q.2 : ℝ) := by rw [hx] at hp'; linarith
        exact Prod.ext hx (Int.cast_inj.mp (mul_left_cancel₀ hb hy))
    exact cap.trans (by decide)

/-- The actual real point set is five-free in the Formal Conjectures sense. -/
theorem five_free : NonCollinearFor 5 (drawing : Set ℝ²) := by
  intro A hA finite hcard collinear
  obtain ⟨p, v, h⟩ := collinear_iff_exists_forall_eq_smul_vadd A |>.mp collinear
  let a : ℝ := if v 0 = 0 then 1 else -v 1
  let b : ℝ := v 0
  have normal : a ≠ 0 ∨ b ≠ 0 := by
    by_cases hv : v 0 = 0 <;> simp [a, b, hv]
  have perp : a * v 0 + b * v 1 = 0 := by
    by_cases hv : v 0 = 0
    · simp [a, b, hv]
    · simp [a, b, hv]; ring
  let c := a * p 0 + b * p 1
  have sub : finite.toFinset ⊆ drawing.filter (fun q => a * q 0 + b * q 1 = c) := by
    intro q hq
    have hqA := finite.mem_toFinset.mp hq
    refine Finset.mem_filter.mpr ⟨hA hqA, ?_⟩
    obtain ⟨r, rfl⟩ := h q hqA
    change a * (r * v 0 + p 0) + b * (r * v 1 + p 1) = c
    linear_combination r * perp
  have hc : finite.toFinset.card = 5 := (Set.ncard_eq_toFinset_card A finite).symm.trans hcard
  have hle := (Finset.card_le_card sub).trans (covector_cap a b c normal)
  omega

/-- Each chord passes through a listed dot on every rail. -/
theorem chord_dots : ∀ e : Record, ∀ x ∈ rails, (x, height e x) ∈ dots := by decide

/-- A chord is specified by its endpoints, whose heights are exactly the row and column labels. -/
theorem chord_endpoints (e : Record) :
    height e 0 = 10 * (e.1.val : ℤ) ∧ height e 5 = 15 * (e.2.val : ℤ) := by
  constructor <;> unfold height <;> ring

/-- The full two-by-two outer board consists of four distinct chords. -/
theorem distinct_chords : Function.Injective (fun e : Record => (height e 0, height e 5)) := by
  intro e f eq
  apply Prod.ext
  · apply Fin.ext
    have h : height e 0 = height f 0 := congrArg Prod.fst eq
    rw [(chord_endpoints e).1, (chord_endpoints f).1] at h
    omega
  · apply Fin.ext
    have h : height e 5 = height f 5 := congrArg Prod.snd eq
    rw [(chord_endpoints e).2, (chord_endpoints f).2] at h
    omega

/-- Every selected chord has exactly four points on its real line. -/
theorem chord_card (e : Record) :
    (drawing.filter (fun p => p 1 =
      (3 * (e.2.val : ℝ) - 2 * (e.1.val : ℝ)) * p 0 + 10 * (e.1.val : ℝ))).card = 4 := by
  let m : ℝ := 3 * (e.2.val : ℝ) - 2 * (e.1.val : ℝ)
  let k : ℝ := 10 * (e.1.val : ℝ)
  change (drawing.filter (fun p => p 1 = m * p 0 + k)).card = 4
  apply le_antisymm
  · refine (Finset.card_le_card (t := drawing.filter (fun p => -m * p 0 + p 1 = k)) ?_).trans ?_
    · intro p hp
      obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp, by linarith⟩
    · simpa only [one_mul] using covector_cap (-m) 1 k (Or.inr one_ne_zero)
  · have hc : rails.card = 4 := by decide
    rw [← hc]
    apply Finset.card_le_card_of_injOn (fun x => point (x, height e x))
    · intro x hx
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem point (chord_dots e x hx), ?_⟩
      simp only [point_zero, point_one, height, Int.cast_add, Int.cast_mul, Int.cast_sub,
        Int.cast_natCast, Int.cast_ofNat, m, k]
      ring
    · exact fun x _ y _ h => congrArg Prod.fst (point_injective h)

/-- The interior role becomes exterior, and conversely, after the cut at one. -/
theorem chart_orders :
    (0 : ℝ) < 2 ∧ (2 : ℝ) < 5 ∧
    (1 - 2 : ℝ)⁻¹ < (1 - 5 : ℝ)⁻¹ ∧ (1 - 5 : ℝ)⁻¹ < (1 - (-10) : ℝ)⁻¹ ∧
    (1 - (-10) : ℝ)⁻¹ < (1 - 0 : ℝ)⁻¹ := by norm_num

/-- The cut lies on none of the four rails. -/
theorem chart_off_pole : ∀ x ∈ rails, x ≠ 1 := by decide

/-- The projective image of a chord is again a real straight line. -/
theorem chart_chord (e : Record) (x : ℤ) (hx : x ≠ 1) :
    let m : ℝ := 3 * (e.2.val : ℝ) - 2 * (e.1.val : ℝ)
    let k : ℝ := 10 * (e.1.val : ℝ)
    (height e x : ℝ) / (1 - (x : ℝ)) = (m + k) * (1 - (x : ℝ))⁻¹ - m := by
  intro m k
  have hn : 1 - (x : ℝ) ≠ 0 := by
    intro h
    apply hx
    apply (Int.cast_inj (α := ℝ)).mp
    simpa only [Int.cast_one] using (sub_eq_zero.mp h).symm
  have he : (height e x : ℝ) = k + m * (x : ℝ) := by
    simp only [height, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_ofNat, m, k]
  rw [he]
  field_simp [hn]
  ring

/-- The two off-diagonal records through the same interior point. -/
def interior : Finset Record := Finset.univ.filter (fun e => height e 2 = 6)

/-- The two diagonal records through the same exterior point. -/
def exterior : Finset Record := Finset.univ.filter (fun e => height e (-10) = 0)

/-- Each chart's separate obligation for the repeated label admits a one-record survivor. -/
theorem separate_prefixes :
    (∃ F : Finset Record, F.card ≤ 1 ∧ (interior \ F).card ≤ 1) ∧
    (∃ F : Finset Record, F.card ≤ 1 ∧ (exterior \ F).card ≤ 1) := by
  exact ⟨⟨{(0, 1)}, by decide, by decide⟩, ⟨{(0, 0)}, by decide, by decide⟩⟩

/-- The joint cover bound fails for the two singletons if rotated charts are combined. -/
theorem joint_cover_fails :
    (interior ∪ exterior).card > 1 * (1 + 1) + (2 - 1) * (2 - 1) := by decide

/-- Even an arbitrary one-record survivor cannot meet both charts' prefix obligations. -/
theorem no_common_prefix :
    ¬ ∃ F : Finset Record, F.card ≤ 1 ∧ (interior \ F).card ≤ 1 ∧ (exterior \ F).card ≤ 1 := by
  rintro ⟨F, hF, hi, he⟩
  have hci : interior.card = 2 := by decide
  have hce : exterior.card = 2 := by decide
  have pi := Finset.card_sdiff_add_card_inter interior F
  have pe := Finset.card_sdiff_add_card_inter exterior F
  have disjoint : Disjoint interior exterior := by decide
  have sub : (interior ∩ F) ∪ (exterior ∩ F) ⊆ F :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint
    (disjoint.mono Finset.inter_subset_left Finset.inter_subset_left)] at le
  omega

/-- Two surviving records are sufficient for the repeated labels. -/
theorem two_survivors_suffice :
    ∃ F : Finset Record, F.card = 2 ∧ (interior \ F).card ≤ 1 ∧ (exterior \ F).card ≤ 1 := by
  exact ⟨{(0, 0), (0, 1)}, by decide, by decide, by decide⟩

#print axioms drawing_card
#print axioms five_free
#print axioms chord_card
#print axioms distinct_chords
#print axioms chart_orders
#print axioms chart_off_pole
#print axioms chart_chord
#print axioms separate_prefixes
#print axioms joint_cover_fails
#print axioms no_common_prefix
#print axioms two_survivors_suffice

end H2OppositeFans
