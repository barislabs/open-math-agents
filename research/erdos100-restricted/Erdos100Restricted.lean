import FormalConjectures.ErdosProblems.«100»
import Mathlib.Data.Finset.CastCard
import Mathlib.Geometry.Euclidean.Basic

/-!
# Restricted diameter bounds for Erdős Problem 100

Credit: AI agents by Baris Ari

The distance-separation hypothesis is the one in `Erdos100.DistancesSeparated`.
The source problem is https://www.erdosproblems.com/100. For an asymptotically stronger bound
for points on a circle, see Seiichi Iwama, https://aixiv.online/abs/2611.03546.

Each positive pinned distance gives a different integer part between one and the floor of
the diameter. On a circle a pin gives at most two points at each positive distance, by the
two-circle intersection bound. On a line a point of least affine parameter gives distinct
distances to every other point.
-/

namespace Erdos100.Restricted

open scoped EuclideanGeometry Classical

/-- The set of distinct distances to the other points of a finite set. -/
noncomputable def distinctDistancesFrom (A : Finset ℝ²) (p : ℝ²) : Finset ℝ :=
  (A.erase p).image (fun q ↦ dist q p)

/-- The number of positive pinned distances in a separated set is at most its diameter. -/
theorem card_distinctDistancesFrom_le_diam {A : Finset ℝ²} (hA : DistancesSeparated A)
    {p : ℝ²} (hp : p ∈ A) :
    ((distinctDistancesFrom A p).card : ℝ) ≤ Metric.diam (A : Set ℝ²) := by
  let D := Metric.diam (A : Set ℝ²)
  have hcard : (distinctDistancesFrom A p).card ≤ (Finset.Icc 1 ⌊D⌋).card := by
    apply Finset.card_le_card_of_injOn Int.floor
    · intro d hd
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hqp, hqA⟩ := Finset.mem_erase.mp hq
      have hpos : 1 ≤ dist q p := by
        simpa [abs_of_nonneg, dist_nonneg] using
          hA q p p p hqA hp hp hp (by simpa using (dist_ne_zero.mpr hqp))
      exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using hpos),
        Int.floor_mono (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hqA hp)⟩
    · intro d hd e he hfloor
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      by_contra hne
      have hgap := hA x p y p (Finset.mem_of_mem_erase hx) hp (Finset.mem_of_mem_erase hy) hp hne
      exact hgap.not_gt (Int.abs_sub_lt_one_of_floor_eq_floor hfloor)
  simp [Int.card_Icc, Int.floor_toNat] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le Metric.diam_nonneg)

/-- A positive pinned distance on a circle occurs at most twice. -/
theorem card_filter_dist_le_two {A : Finset ℝ²} {c p : ℝ²} {R r : ℝ}
    (hA : (A : Set ℝ²) ⊆ Metric.sphere c R) (hp : p ∈ A) (hr : 0 < r) :
    (A.filter (fun q ↦ dist q p = r)).card ≤ 2 := by
  by_contra! hlarge
  simp only [Finset.two_lt_card, Finset.mem_filter] at hlarge
  obtain ⟨x, ⟨hx, hxr⟩, y, ⟨hy, hyr⟩, z, ⟨hz, hzr⟩, hxy, hxz, hyz⟩ := hlarge
  have hcp : c ≠ p := by
    intro hc
    subst c
    have hR : R = 0 := (hA hp : dist p p = R).symm.trans (dist_self p)
    exact hr.ne' (hxr.symm.trans ((hA hx : dist x p = R).trans hR))
  have hdim : Module.finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
  exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim hcp hxy
    (hA hx) (hA hy) (hA hz) hxr hyr hzr).elim hxz.symm hyz.symm

/-- Every point of a finite set on a circle pins at least half of the other points. -/
theorem card_le_two_mul_card_distinctDistancesFrom_add_one {A : Finset ℝ²} {c p : ℝ²} {R : ℝ}
    (hA : (A : Set ℝ²) ⊆ Metric.sphere c R) (hp : p ∈ A) :
    A.card ≤ 2 * (distinctDistancesFrom A p).card + 1 := by
  rw [← Finset.card_erase_add_one hp, Nat.add_le_add_iff_right]
  apply Finset.card_le_mul_card_image (A.erase p) 2
  rintro r hr
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
    (card_filter_dist_le_two hA hp (dist_pos.mpr (Finset.mem_erase.mp hq).1))

/-- A separated planar set on a circle has diameter at least half its cardinality minus a half. -/
theorem half_card_sub_one_le_diam_of_subset_sphere {A : Finset ℝ²} {c : ℝ²} {R : ℝ}
    (hA : DistancesSeparated A) (hcircle : (A : Set ℝ²) ⊆ Metric.sphere c R) :
    ((A.card : ℝ) - 1) / 2 ≤ Metric.diam (A : Set ℝ²) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · norm_num
  · have hcount : (A.card : ℝ) ≤ 2 * (distinctDistancesFrom A p).card + 1 := by
      exact_mod_cast card_le_two_mul_card_distinctDistancesFrom_add_one hcircle hp
    linarith [card_distinctDistancesFrom_le_diam hA hp]

/-- An endpoint of a nonempty finite collinear set gives an injective pinned-distance map. -/
theorem exists_mem_injOn_dist_of_collinear {A : Finset ℝ²} (hA : A.Nonempty)
    (hline : Collinear ℝ (A : Set ℝ²)) :
    ∃ p ∈ A, Set.InjOn (fun q ↦ dist q p) (A : Set ℝ²) := by
  obtain ⟨o, v, hparam⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hline
  choose! t ht using hparam
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image A t hA
  have hdist (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      dist x y = |t x - t y| * ‖v‖ := by
    conv_lhs => rw [ht x hx, ht y hy]
    rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  refine ⟨p, hp, fun x hx y hy hxy ↦ dist_eq_zero.mp ?_⟩
  simp only [hdist x hx p hp, hdist y hy p hp, abs_of_nonneg (sub_nonneg.mpr (hmin x hx)),
    abs_of_nonneg (sub_nonneg.mpr (hmin y hy))] at hxy
  have hzero : (t x - t y) * ‖v‖ = 0 := by linarith only [hxy]
  rw [hdist x hx y hy, ← abs_of_nonneg (norm_nonneg v), ← abs_mul, hzero, abs_zero]

/-- A separated collinear set has diameter at least its cardinality minus one. -/
theorem card_sub_one_le_diam_of_collinear {A : Finset ℝ²} (hA : DistancesSeparated A)
    (hline : Collinear ℝ (A : Set ℝ²)) :
    (A.card : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²) := by
  rcases A.eq_empty_or_nonempty with rfl | hnonempty
  · simp
  obtain ⟨p, hp, hinj⟩ := exists_mem_injOn_dist_of_collinear hnonempty hline
  have hcount : (distinctDistancesFrom A p).card = (A.erase p).card :=
    Finset.card_image_of_injOn (hinj.mono (Finset.erase_subset _ _))
  simpa only [hcount, Finset.cast_card_erase_of_mem hp] using
    card_distinctDistancesFrom_le_diam hA hp

end Erdos100.Restricted

#print axioms Erdos100.Restricted.card_distinctDistancesFrom_le_diam
#print axioms Erdos100.Restricted.card_filter_dist_le_two
#print axioms Erdos100.Restricted.card_le_two_mul_card_distinctDistancesFrom_add_one
#print axioms Erdos100.Restricted.half_card_sub_one_le_diam_of_subset_sphere
#print axioms Erdos100.Restricted.exists_mem_injOn_dist_of_collinear
#print axioms Erdos100.Restricted.card_sub_one_le_diam_of_collinear
