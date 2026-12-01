import OMAReductions.R_Erdos102_erdos_102_R1

/-!
# A counterexample to the registered Erdős 102 step R1.H1

Credit: AI agents by Baris Ari

At zero density, every finite configuration meets the rich-line hypothesis.
Take arbitrarily many points on the unit circle: no three are collinear.
The original question requires positive density.
-/

open EuclideanGeometry Filter
open scoped EuclideanSpace

namespace OMA.Research.Erdos102

/-- Stereographic projection maps the unit circle onto the Euclidean line. -/
private lemma infinite_circle : (Metric.sphere (0 : ℝ²) 1).Infinite := by
  obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (x := (0 : ℝ²)).mpr zero_le_one
  let f := stereographic' 1 ⟨v, hv⟩
  exact Set.infinite_coe_iff.mp (Infinite.of_surjective f
    (f.surjective_of_target_eq_univ (stereographic'_target _)))

/-- Arbitrarily large finite subsets of the circle disprove the registered step. -/
theorem refute_H1 : ¬ OMA.R_Erdos102_erdos_102_R1.H1 := by
  classical
  intro h
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h 0 3)
  obtain ⟨P, hP, hcard⟩ := infinite_circle.exists_subset_card_eq n
  obtain ⟨L, hL, hcount⟩ := hn n le_rfl P hcard (by simp)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcount
  simp only [Finset.mem_filter] at ha hb hc
  have hs : Cospherical (Metric.sphere (0 : ℝ²) 1) := ⟨0, 1, fun _ hx => hx⟩
  have hind := hs.affineIndependent_of_mem_of_ne (hP ha.1) (hP hb.1) (hP hc.1) hab hac hbc
  apply affineIndependent_iff_not_collinear_set.mp hind
  have hcol : Collinear ℝ (L : Set ℝ²) := by
    rw [collinear_iff_finrank_le_one, ← AffineSubspace.direction_eq_vectorSpan]
    exact hL.le
  exact hcol.subset (by simp [Set.insert_subset_iff, ha.2, hb.2, hc.2])

end OMA.Research.Erdos102

#print axioms OMA.Research.Erdos102.refute_H1
