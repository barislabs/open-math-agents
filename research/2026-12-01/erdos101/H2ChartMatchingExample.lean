import H2ChartMatching
import H2OppositeFans

/-!
# The sharp opposite-chart example

AI agents by Baris Ari.

The verified ten-point drawing needs one survivor for each individual chart
and two for the two charts together. The repeated middle labels lie on
disjoint pairs of chords. Thus they give a cut with deficiency exactly two.
-/

namespace H2ChartMatchingExample

open H2ChartMatching H2OppositeFans

abbrev E : Finset Record := Finset.univ

/-- Index the heights 0, 6 and 12 on the rail at 2. -/
def left (e : Record) : Fin 3 := ⟨e.1.val + e.2.val, by omega⟩

/-- Index the heights −30, 0 and 30 on the rail at −10. -/
def right (e : Record) : Fin 3 := ⟨e.1.val + 1 - e.2.val, by omega⟩

/-- The two finite label maps recover the original geometric heights exactly. -/
theorem chart_labels (e : Record) :
    height e 2 = 6 * (left e).val ∧ height e (-10) = 30 * ((right e).val - 1 : ℤ) := by
  revert e
  decide


/-- The slope of the original affine chord is the coefficient in its height function. -/
def affineSlope (e : Record) : ℤ := 3 * (e.2.val : ℤ) - 2 * (e.1.val : ℤ)

/-- At the cut at one the slope is the old slope plus the old intercept. -/
def cutSlope (e : Record) : ℤ := affineSlope e + 10 * (e.1.val : ℤ)

/-- The cut-slope formula agrees with the real chart used in the five-free drawing. -/
theorem cut_slope_eq (e : Record) (x : ℤ) (hx : x ≠ 1) :
    (height e x : ℝ) / (1 - (x : ℝ)) =
      (cutSlope e : ℝ) * (1 - (x : ℝ))⁻¹ - (affineSlope e : ℝ) := by
  simpa only [cutSlope, affineSlope, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat] using chart_chord e x hx

/-- The unique least slopes delete different fans and leave two distinct singleton sets. -/
theorem actual_prefixes :
    (∀ e : Record, e ≠ (1, 0) → affineSlope (1, 0) < affineSlope e) ∧
    (∀ e : Record, e ≠ (0, 0) → cutSlope (0, 0) < cutSlope e) ∧
    E.filter (fun e => e.1 ≠ 1 ∧ e.2 ≠ 0) = {(0, 1)} ∧
    E.filter (fun e => e.1 ≠ 0 ∧ e.2 ≠ 0) = {(1, 1)} := by decide

/-- This cut covers all four records with one label from each chart. -/
theorem repeated_label_cut :
    (incident E left right {1} {1}).card = 4 := by
  have cover : ∀ e : Record, left e = 1 ∨ right e = 1 := by decide
  have eq : incident E left right {1} {1} = E := by
    ext e
    simp [incident, cover e]
  rw [eq]
  decide

/-- The two separate one-survivor bounds hold for all labels in their charts. -/
theorem separate_budgets :
    (∃ F ⊆ E, F.card ≤ 1 ∧ Fits (E \ F) left 1) ∧
    (∃ G ⊆ E, G.card ≤ 1 ∧ Fits (E \ G) right 1) := by
  refine ⟨⟨{(0, 1)}, Finset.subset_univ _, by decide, ?_⟩,
    ⟨{(1, 1)}, Finset.subset_univ _, by decide, ?_⟩⟩
  · apply (fits_one_iff _ _).mpr
    change ∀ ⦃a⦄, a ∈ E \ {(0, 1)} → ∀ ⦃b⦄, b ∈ E \ {(0, 1)} →
      left a = left b → a = b
    decide
  · apply (fits_one_iff _ _).mpr
    change ∀ ⦃a⦄, a ∈ E \ {(1, 1)} → ∀ ⦃b⦄, b ∈ E \ {(1, 1)} →
      right a = right b → a = b
    decide

/-- The exact common budget on the genuine drawing is two. -/
theorem sharp_budget (c : ℕ) :
    (∃ F ⊆ E, F.card ≤ c ∧ Fits (E \ F) left 1 ∧ Fits (E \ F) right 1) ↔ 2 ≤ c := by
  constructor
  · intro feasible
    have cut := (survivor_budget_iff E left right 1 c).mp feasible {1} {1}
    rw [repeated_label_cut] at cut
    have h : ({1} : Finset (Fin 3)).card = 1 := by simp
    rw [h] at cut
    omega
  · intro hc
    obtain ⟨⟨F, hF, cF, hl⟩, ⟨G, hG, cG, hr⟩⟩ := separate_budgets
    obtain ⟨hl', hr', cFG⟩ := union_survivors E F G left right 1 hl hr
    exact ⟨F ∪ G, Finset.union_subset hF hG, by omega, hl', hr'⟩

/-- Both separate budgets are attained and each is strictly positive. -/
theorem separate_minimum :
    (∃ F ⊆ E, F.card = 1 ∧ Fits (E \ F) left 1) ∧
    (∃ G ⊆ E, G.card = 1 ∧ Fits (E \ G) right 1) ∧
    ¬ Fits E left 1 ∧ ¬ Fits E right 1 := by
  obtain ⟨⟨F, hF, cF, hl⟩, ⟨G, hG, cG, hr⟩⟩ := separate_budgets
  have nleft : ¬ Fits E left 1 := by
    intro h
    have both := (sharp_budget 1).mp ⟨G, hG, cG, h.mono Finset.sdiff_subset, hr⟩
    omega
  have nright : ¬ Fits E right 1 := by
    intro h
    have both := (sharp_budget 1).mp ⟨F, hF, cF, hl, h.mono Finset.sdiff_subset⟩
    omega
  have fpos : 0 < F.card := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [Finset.card_eq_zero.mp zero, Finset.sdiff_empty] at hl
    exact nleft hl
  have gpos : 0 < G.card := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [Finset.card_eq_zero.mp zero, Finset.sdiff_empty] at hr
    exact nright hr
  exact ⟨⟨F, hF, by omega, hl⟩, ⟨G, hG, by omega, hr⟩, nleft, nright⟩

/-- The largest matching of the two geometric palettes has exactly two edges. -/
theorem sharp_matching :
    (∃ M ⊆ E.image (fun e => (left e, right e)), M.card = 2 ∧
      Set.InjOn Prod.fst (M : Set (Fin 3 × Fin 3)) ∧
      Set.InjOn Prod.snd (M : Set (Fin 3 × Fin 3))) ∧
    (∀ M ⊆ E.image (fun e => (left e, right e)),
      Set.InjOn Prod.fst (M : Set (Fin 3 × Fin 3)) →
      Set.InjOn Prod.snd (M : Set (Fin 3 × Fin 3)) → M.card ≤ 2) := by
  have total : E.card = 4 := by decide
  constructor
  · apply (matching_iff E left right 2).mp
    obtain ⟨F, sub, budget, hl, hr⟩ := (sharp_budget 2).mpr le_rfl
    have size := Finset.card_sdiff_add_card_eq_card sub
    have low := (sharp_budget F.card).mp ⟨F, sub, le_rfl, hl, hr⟩
    exact ⟨E \ F, Finset.sdiff_subset, by omega, hl, hr⟩
  · intro M sub il ir
    obtain ⟨D, hd, eq, hl, hr⟩ :=
      (matching_iff E left right M.card).mpr ⟨M, sub, rfl, il, ir⟩
    have balance := Finset.card_sdiff_add_card_eq_card hd
    rw [← show E \ (E \ D) = D by simp [sdiff_sdiff_right_self]] at hl hr
    have low := (sharp_budget (E \ D).card).mp
      ⟨E \ D, Finset.sdiff_subset, le_rfl, hl, hr⟩
    omega

#print axioms chart_labels
#print axioms cut_slope_eq
#print axioms actual_prefixes
#print axioms repeated_label_cut
#print axioms separate_budgets
#print axioms sharp_budget
#print axioms separate_minimum
#print axioms sharp_matching

end H2ChartMatchingExample

