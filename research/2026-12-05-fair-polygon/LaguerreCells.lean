import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Voronoi cells for convex fair partitions

For a compact convex planar set and finitely many distinct sites, clipping
weighted Voronoi cells gives compact convex pieces. The cells cover the set
and any two overlap in a null line, so their areas add to the original area.
The area of each cell varies continuously as the sites and weights vary
through configurations of distinct sites. With two fixed distinct sites, a
weight can be chosen to attain any prescribed area between zero and the
total area.

Source: Akopyan, Avvakumov and Karasev, arXiv:1804.03057v14, Sections 2.1 and 5.
Credit: AI agents by Baris Ari (@barislabs).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace FairPolygon

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {ι : Type*}

/-- The squared distance to a site after subtracting its weight. -/
noncomputable def powerCost (sites : ι → Plane) (weights : ι → ℝ) (i : ι) (x : Plane) : ℝ :=
  ‖x - sites i‖ ^ 2 - weights i

/-- The closed power cell of a site clipped to the given set. -/
def cell (K : Set Plane) (sites : ι → Plane) (weights : ι → ℝ) (i : ι) : Set Plane :=
  {x ∈ K | ∀ j, powerCost sites weights i x ≤ powerCost sites weights j x}

/-- Clipping keeps the cell inside the original set. -/
theorem cell_subset (K : Set Plane) (sites : ι → Plane) (weights : ι → ℝ) (i : ι) :
    cell K sites weights i ⊆ K := fun _ hx => hx.1

/-- An affine level separating the two weighted sites. -/
noncomputable def offset (sites : ι → Plane) (weights : ι → ℝ) (i j : ι) : ℝ :=
  (‖sites j‖ ^ 2 - ‖sites i‖ ^ 2 + weights i - weights j) / 2

/-- Subtracting two squared-distance costs cancels the quadratic term in the point. -/
theorem powerCost_sub (sites : ι → Plane) (weights : ι → ℝ) (i j : ι) (x : Plane) :
    powerCost sites weights i x - powerCost sites weights j x =
      2 * (innerSL ℝ (sites j - sites i) x - offset sites weights i j) := by
  simp only [powerCost, offset, norm_sub_sq_real, innerSL_apply_apply, inner_sub_left]
  rw [real_inner_comm (sites j) x, real_inner_comm (sites i) x]
  ring

/-- Power cells are intersections of the body with closed comparison half-spaces. -/
theorem cell_eq_halfSpaces (K : Set Plane) (sites : ι → Plane) (weights : ι → ℝ) (i : ι) :
    cell K sites weights i = K ∩ ⋂ j, {x | innerSL ℝ (sites j - sites i) x ≤
      offset sites weights i j} := by
  ext x
  simp only [cell, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  have h := powerCost_sub sites weights i j x
  constructor <;> intro hc <;> linarith

/-- Clipped cells of a closed set are closed. -/
theorem isClosed_cell {K : Set Plane} (hK : IsClosed K) (sites : ι → Plane)
    (weights : ι → ℝ) (i : ι) : IsClosed (cell K sites weights i) := by
  rw [cell_eq_halfSpaces]
  exact hK.inter (isClosed_iInter fun j =>
    isClosed_le (innerSL ℝ (sites j - sites i)).continuous continuous_const)

/-- Clipped cells of a convex set are convex. -/
theorem convex_cell {K : Set Plane} (hK : Convex ℝ K) (sites : ι → Plane)
    (weights : ι → ℝ) (i : ι) : Convex ℝ (cell K sites weights i) := by
  rw [cell_eq_halfSpaces]
  exact hK.inter (convex_iInter fun j => convex_halfSpace_le
    (innerSL ℝ (sites j - sites i)).toLinearMap.isLinear _)

/-- Clipped cells of a compact set are compact. -/
theorem isCompact_cell {K : Set Plane} (hK : IsCompact K) (sites : ι → Plane)
    (weights : ι → ℝ) (i : ι) : IsCompact (cell K sites weights i) :=
  hK.of_isClosed_subset (isClosed_cell hK.isClosed sites weights i) (cell_subset K sites weights i)

/-- Each point of the body belongs to a cell that achieves the smallest power cost. -/
theorem iUnion_cell [Fintype ι] [Nonempty ι] (K : Set Plane) (sites : ι → Plane)
    (weights : ι → ℝ) : (⋃ i, cell K sites weights i) = K := by
  classical
  apply Subset.antisymm (iUnion_subset (cell_subset K sites weights))
  intro x hx
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => powerCost sites weights i x) Finset.univ_nonempty
  exact mem_iUnion.2 ⟨i, hx, fun j => hmin j (Finset.mem_univ j)⟩

/-- A nonzero linear functional has a null level set for planar Lebesgue measure. -/
theorem volume_linear_level (L : Plane →L[ℝ] ℝ) (hL : L ≠ 0) (r : ℝ) :
    volume {x | L x = r} = 0 := by
  let W := (affineSpan ℝ ({r} : Set ℝ)).comap L.toLinearMap.toAffineMap
  have hW : (W : Set Plane) = {x | L x = r} := by
    rw [AffineSubspace.coe_comap, AffineSubspace.coe_affineSpan_singleton]
    rfl
  rw [← hW]
  apply Measure.addHaar_affineSubspace
  intro htop
  have hall (x : Plane) : L x = r := by
    change x ∈ {x | L x = r}
    rw [← hW, htop]
    exact Set.mem_univ x
  exact hL (ContinuousLinearMap.ext fun x => (hall x).trans (by simpa using (hall 0).symm))

/-- Distinct sites can tie only on a null affine level. -/
theorem volume_tie {sites : ι → Plane} {i j : ι} (hij : sites i ≠ sites j)
    (weights : ι → ℝ) : volume {x | powerCost sites weights i x =
      powerCost sites weights j x} = 0 := by
  have hL : innerSL ℝ (sites j - sites i) ≠ 0 := by
    intro h
    have hn := congrArg norm h
    rw [innerSL_apply_norm, norm_zero] at hn
    exact hij (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  apply measure_mono_null _ (volume_linear_level _ hL (offset sites weights i j))
  intro x hx
  change powerCost sites weights i x = powerCost sites weights j x at hx
  change innerSL ℝ (sites j - sites i) x = offset sites weights i j
  linarith [powerCost_sub sites weights i j x]

/-- Distinct clipped cells intersect only where their two power costs agree. -/
theorem volume_cell_inter {K : Set Plane} {sites : ι → Plane} {i j : ι}
    (hij : sites i ≠ sites j) (weights : ι → ℝ) :
    volume (cell K sites weights i ∩ cell K sites weights j) = 0 := by
  apply measure_mono_null _ (volume_tie hij weights)
  intro x hx
  exact le_antisymm (hx.1.2 j) (hx.2.2 i)

/-- The interiors of cells from distinct sites are disjoint. -/
theorem disjoint_interior_cell {K : Set Plane} {sites : ι → Plane} {i j : ι}
    (hij : sites i ≠ sites j) (weights : ι → ℝ) :
    Disjoint (interior (cell K sites weights i)) (interior (cell K sites weights j)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  exact volume.interior_eq_empty_of_null (volume_cell_inter hij weights)

/-- The total area equals the sum of the cell areas. -/
theorem sum_cell_volume [Fintype ι] [Nonempty ι] {K : Set Plane} (hK : IsClosed K)
    {sites : ι → Plane} (hs : Function.Injective sites) (weights : ι → ℝ) :
    ∑ i, volume (cell K sites weights i) = volume K := by
  calc
    _ = volume (⋃ i, cell K sites weights i) := by
      rw [← tsum_fintype (L := SummationFilter.unconditional ι)]
      exact (measure_iUnion₀ (fun _ _ hij => volume_cell_inter (hs.ne hij) weights)
        (fun i => (isClosed_cell hK sites weights i).measurableSet.nullMeasurableSet)).symm
    _ = volume K := congrArg volume (iUnion_cell K sites weights)

/-- A configuration is a family of pairwise distinct sites. -/
abbrev Configuration (ι : Type*) := {sites : ι → Plane // Function.Injective sites}

/-- The power cost at a fixed point varies continuously with its parameter. -/
theorem continuous_powerCost_parameter (i : ι) (x : Plane) :
    Continuous (fun z : Configuration ι × (ι → ℝ) => powerCost z.1.1 z.2 i x) := by
  have hs : Continuous (fun z : Configuration ι × (ι → ℝ) => z.1.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hw : Continuous (fun z : Configuration ι × (ι → ℝ) => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact ((continuous_const.sub hs).norm.pow 2).sub hw

/-- Cell area is continuous in the sites and the weights through distinct configurations. -/
theorem continuous_cell_volume [Fintype ι] {K : Set Plane} (hK : IsCompact K) (i : ι) :
    Continuous (fun z : Configuration ι × (ι → ℝ) => volume (cell K z.1.1 z.2 i)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 z)
    ((isClosed_cell hK.isClosed z.1.1 z.2 i).measurableSet)
    (fun u => (isClosed_cell hK.isClosed u.1.1 u.2 i).measurableSet)
    hK.isClosed.measurableSet hK.measure_lt_top.ne
    (Eventually.of_forall fun u => cell_subset K u.1.1 u.2 i) ?_
  have htie : ∀ᵐ x ∂(volume : Measure Plane), ∀ j : ι, j ≠ i →
      powerCost z.1.1 z.2 i x ≠ powerCost z.1.1 z.2 j x := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j = i
    · simp [hj]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_tie (z.1.2.ne (Ne.symm hj)) z.2)]
      with x hx
    exact fun _ => hx
  filter_upwards [htie] with x hx
  have hlocal : ∀ᶠ u in 𝓝 z, ∀ j : ι,
      powerCost u.1.1 u.2 i x ≤ powerCost u.1.1 u.2 j x ↔
        powerCost z.1.1 z.2 i x ≤ powerCost z.1.1 z.2 j x := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · simp [hj]
    have hi₀ := (continuous_powerCost_parameter i x).continuousAt (x := z)
    have hj₀ := (continuous_powerCost_parameter j x).continuousAt (x := z)
    rcases lt_or_gt_of_ne (hx j hj) with hlt | hgt
    · filter_upwards [hi₀.eventually_lt hj₀ hlt] with u hu
      exact iff_of_true hu.le hlt.le
    · filter_upwards [hj₀.eventually_lt hi₀ hgt] with u hu
      exact iff_of_false (not_le.mpr hu) (not_le.mpr hgt)
  filter_upwards [hlocal] with u hu
  exact and_congr Iff.rfl (forall_congr' hu)

/-- Two fixed distinct sites realise every prescribed first-cell area. -/
theorem exists_two_cell_volume {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (sites : Configuration (Fin 2)) (a : ℝ≥0∞) (ha : a ≤ volume K) :
    ∃ weights : Fin 2 → ℝ, volume (cell K sites.1 weights 0) = a := by
  let weights := fun (t : ℝ) (i : Fin 2) => if i = 0 then t else 0
  let d := fun x : Plane => ‖x - sites.1 0‖ ^ 2 - ‖x - sites.1 1‖ ^ 2
  let g := (fun z : Configuration (Fin 2) × (Fin 2 → ℝ) => volume (cell K z.1.1 z.2 0)) ∘
    fun t : ℝ => (sites, weights t)
  have hmem (t : ℝ) (x : Plane) : x ∈ cell K sites.1 (weights t) 0 ↔ x ∈ K ∧ d x ≤ t := by
    simp [cell, Fin.forall_fin_two, powerCost, weights, d, add_comm]
  have hd : Continuous d :=
    ((continuous_id.sub continuous_const).norm.pow 2).sub
      ((continuous_id.sub continuous_const).norm.pow 2)
  have hw : Continuous weights := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [weights, if_pos hi]
      exact continuous_id
    · simpa only [weights, if_neg hi] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hg : Continuous g := by
    have hs : Continuous (fun _ : ℝ => sites) := continuous_const
    simpa only [g] using (continuous_cell_volume hK (0 : Fin 2)).comp (hs.prodMk hw)
  obtain ⟨lo, _, hlo⟩ := hK.exists_isMinOn hne hd.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := hK.exists_isMaxOn hne hd.continuousOn
  have hinterval : d lo - 1 ≤ d hi := (sub_le_self _ zero_le_one).trans (hlo hhi)
  have hzero : cell K sites.1 (weights (d lo - 1)) 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxK, hxd⟩ := (hmem _ _).mp hx
    exact (sub_lt_self _ zero_lt_one).not_ge ((hlo hxK).trans hxd)
  have hwhole : cell K sites.1 (weights (d hi)) 0 = K := by
    ext x
    exact (hmem _ _).trans (and_iff_left_of_imp fun hx => hmax hx)
  have hgoal : a ∈ Icc (g (d lo - 1)) (g (d hi)) := by
    simp only [g, Function.comp_apply, hzero, measure_empty, hwhole]
    exact ⟨zero_le, ha⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hinterval hg.continuousOn hgoal
  exact ⟨weights t, ht⟩

/-- At two fixed distinct sites, some weights give both cells half of the total area. -/
theorem exists_two_equal_area_cells {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (sites : Configuration (Fin 2)) :
    ∃ w : Fin 2 → ℝ, volume (cell K sites.1 w 0) = volume K / 2 ∧
      volume (cell K sites.1 w 1) = volume K / 2 := by
  have hle : volume K / 2 ≤ volume K := ENNReal.half_le_self
  obtain ⟨w, hw⟩ := exists_two_cell_volume hK hne sites (volume K / 2) hle
  have hsum := sum_cell_volume hK.isClosed sites.2 w
  rw [Fin.sum_univ_two, hw] at hsum
  have hfinite : volume K / 2 ≠ ∞ := (hle.trans_lt hK.measure_lt_top).ne
  exact ⟨w, hw, (ENNReal.add_right_inj hfinite).mp (hsum.trans (volume K).add_halves.symm)⟩

end FairPolygon
