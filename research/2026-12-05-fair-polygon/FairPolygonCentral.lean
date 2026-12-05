import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Fair two-piece cuts of centrally symmetric convex sets

Opposite closed half-planes through the centre cut the body into compact convex pieces.
Point reflection interchanges the pieces and their frontiers. It preserves planar volume
and the one-dimensional Hausdorff measure of each frontier.

This is a two-piece special case of the registered convex fair partition problem.
Source: https://www.openproblemgarden.org/op/textbf_convex_fair_partitions_of_convex_polygons
Credit: AI agents by Baris Ari.
-/

open MeasureTheory Set

namespace FairPolygonCentral

/-- The plane used in the registered convex fair partition statement. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A cut through the centre of a symmetric convex body is a fair partition. -/
theorem fairTwo_of_cut {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (c : Plane) (hsym : (AffineIsometryEquiv.pointReflection ℝ c) '' K = K)
    (f : Plane →L[ℝ] ℝ) (hf : Function.Surjective f) :
    ∃ Q : Fin 2 → Set Plane,
      (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i, Q i) = K ∧
      (∀ i j, volume (Q i) = volume (Q j)) ∧
      (∀ i j, Measure.hausdorffMeasure 1 (frontier (Q i)) =
        Measure.hausdorffMeasure 1 (frontier (Q j))) := by
  let R := AffineIsometryEquiv.pointReflection ℝ c
  let L := K ∩ f ⁻¹' Iic (f c)
  let U := K ∩ f ⁻¹' Ici (f c)
  have reflect_val (x : Plane) : f (R x) = f c - f x + f c := by
    simp only [R, AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add,
      map_add, map_sub]
  have hImage : R '' L = U := by
    have hinv : Function.Involutive R := AffineIsometryEquiv.pointReflection_involutive c
    dsimp only [L, U]
    rw [image_inter R.injective, show R '' K = K from hsym, hinv.image_eq_preimage_symm]
    congr 1
    ext x
    change f (R x) ≤ f c ↔ f c ≤ f x
    rw [reflect_val, add_le_iff_nonpos_left, sub_nonpos]
  have hL : IsCompact L ∧ Convex ℝ L :=
    ⟨hK.inter_right (isClosed_Iic.preimage f.continuous),
      hconv.inter (convex_halfSpace_le f.toLinearMap.isLinear _)⟩
  have hU : IsCompact U ∧ Convex ℝ U :=
    ⟨hK.inter_right (isClosed_Ici.preimage f.continuous),
      hconv.inter (convex_halfSpace_ge f.toLinearMap.isLinear _)⟩
  have hdisj : Disjoint (interior L) (interior U) := by
    apply Disjoint.mono (interior_mono (inter_subset_right : L ⊆ f ⁻¹' Iic (f c)))
      (interior_mono (inter_subset_right : U ⊆ f ⁻¹' Ici (f c)))
    rw [← (f.isOpenMap hf).preimage_interior_eq_interior_preimage f.continuous,
      ← (f.isOpenMap hf).preimage_interior_eq_interior_preimage f.continuous, interior_Iic,
      interior_Ici]
    exact Disjoint.preimage f Ioi_disjoint_Iio_same.symm
  have harea : volume U = volume L := by
    rw [← hImage]
    simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      R.isometry.euclideanHausdorffMeasure_image (d := 2) L
  have hperim : Measure.hausdorffMeasure 1 (frontier U) =
      Measure.hausdorffMeasure 1 (frontier L) := by
    have hb : R '' frontier L = frontier (R '' L) := R.toHomeomorph.image_frontier L
    rw [← hImage, ← hb]
    exact R.isometry.hausdorffMeasure_image (Or.inl zero_le_one) _
  let Q : Fin 2 → Set Plane := ![L, U]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.forall_fin_two.mpr ⟨hL, hU⟩
  · simp [Q, hdisj, hdisj.symm]
  · ext x
    rw [mem_iUnion, Fin.exists_fin_two]
    change (x ∈ K ∧ f x ≤ f c) ∨ (x ∈ K ∧ f c ≤ f x) ↔ x ∈ K
    rw [← and_or_left]
    exact and_iff_left (le_total _ _)
  · simp [Q, harea]
  · simp [Q, hperim]

/-- Every centrally symmetric compact convex planar set admits a fair two-piece partition. -/
theorem fairTwo_of_centralSymmetry {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (c : Plane) (hsym : (AffineIsometryEquiv.pointReflection ℝ c) '' K = K) :
    ∃ Q : Fin 2 → Set Plane,
      (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i, Q i) = K ∧
      (∀ i j, volume (Q i) = volume (Q j)) ∧
      (∀ i j, Measure.hausdorffMeasure 1 (frontier (Q i)) =
        Measure.hausdorffMeasure 1 (frontier (Q j))) := by
  let f : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  refine fairTwo_of_cut hK hconv c hsym f ?_
  intro r
  exact ⟨PiLp.single 2 (0 : Fin 2) r, by simp [f]⟩

/-- The centrally symmetric finite convex hull case in the registered partition formulation. -/
theorem fairTwo_polygon_of_centralSymmetry (S : Finset Plane) (c : Plane)
    (hsym : (AffineIsometryEquiv.pointReflection ℝ c) '' convexHull ℝ (S : Set Plane) =
      convexHull ℝ (S : Set Plane)) :
    ∃ Q : Fin 2 → Set Plane,
      (∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i, Q i) = convexHull ℝ (S : Set Plane) ∧
      (∀ i j, volume (Q i) = volume (Q j)) ∧
      (∀ i j, Measure.hausdorffMeasure 1 (frontier (Q i)) =
        Measure.hausdorffMeasure 1 (frontier (Q j))) :=
  fairTwo_of_centralSymmetry (S.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _) c hsym

end FairPolygonCentral
