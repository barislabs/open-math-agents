import H2KnownSums

/-! H2KnownSums compiles the restricted-sum and homogeneous-sum proofs from
the repository's accepted Erdos101.erdos_101.R2.H2 proof. The planar geometry
import replaces its reduction header, which those lemmas do not use.
Ratio-palette application by AI agents by Baris Ari. -/

namespace H2FixedRatio

open EuclideanGeometry Erdos101.ProjectiveSums
open scoped Classical

noncomputable def ratioPairs (S : Finset ℝ²) (r : ℝ) : Finset (ℝ² × ℝ²) :=
  (S ×ˢ S).filter fun e => (1-r) • e.1 + r • e.2 ∈ S

/-- One threshold works simultaneously for every nondegenerate real ratio. -/
theorem uniform_pairs (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ r : ℝ, r ≠ 0 → r ≠ 1 → ((ratioPairs S r).card : ℝ) < ε * (S.card : ℝ)^2 := by
  obtain ⟨N, sparse⟩ := sparse_homogeneous_sums ε pos
  refine ⟨N, ?_⟩
  intro S hn cap r r0 r1
  let a : ℝˣ := Units.mk0 (1 - r) (sub_ne_zero.mpr (Ne.symm r1))
  let b : ℝˣ := Units.mk0 r r0
  apply lt_of_le_of_lt _ (sparse S hn cap (fun _ => a) (fun _ => b) (fun _ => 1))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro e he
  obtain ⟨inside,hit⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨inside, Finset.mem_image.mpr ⟨_,hit,?_⟩⟩
  apply Prod.ext
  · change (1 : ℝ) = (1-r)+r
    ring
  · exact one_smul ℝ _

/-- Lines with some ordered triple of distinct dots in one of the allowed
division ratios. The threshold is uniform even if the palette changes with S. -/
def paletteLines (S : Finset ℝ²) (R : Finset ℝ) : Set (AffineSubspace ℝ ℝ²) :=
  {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | ∃ r ∈ R, ∃ p ∈ S, ∃ q ∈ S,
    p ≠ q ∧ L = line[ℝ,p,q] ∧ (1-r) • p + r • q ∈ S}

theorem sparse_palette (k : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ R : Finset ℝ, R.card ≤ k → 0 ∉ R → 1 ∉ R →
        ((paletteLines S R).ncard : ℝ) < ε * (S.card : ℝ)^2 := by
  classical
  let η := ε / ((k : ℝ) + 1)
  have ηpos : 0 < η := div_pos pos (by positivity)
  obtain ⟨N, sparse⟩ := uniform_pairs η ηpos
  refine ⟨max 1 N,?_⟩
  intro S hn cap R size r0 r1
  let family (r : ℝ) := (ratioPairs S r).image (fun e => line[ℝ,e.1,e.2])
  let U := R.biUnion family
  have incl : paletteLines S R ⊆ (U : Set (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨_,r,hr,p,hp,q,hq,_,rfl,hit⟩
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨(p,q),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩, hit⟩,rfl⟩⟩
  have count : (paletteLines S R).ncard ≤ ∑ r ∈ R, (family r).card := calc
    _ ≤ (U : Set (AffineSubspace ℝ ℝ²)).ncard := Set.ncard_le_ncard incl U.finite_toSet
    _ = U.card := Set.ncard_coe_finset ..
    _ ≤ _ := Finset.card_biUnion_le
  have pointwise (r) (hr : r ∈ R) : ((family r).card : ℝ) ≤ η * (S.card : ℝ)^2 :=
    (Nat.cast_le.mpr Finset.card_image_le).trans (sparse S ((le_max_right ..).trans hn) cap r
      (fun h => r0 (h ▸ hr)) (fun h => r1 (h ▸ hr))).le
  have spos : (0 : ℝ) < S.card := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left ..).trans hn))
  have strict : (k : ℝ) * η < ε := by
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  calc
    _ ≤ ∑ r ∈ R, ((family r).card : ℝ) := by exact_mod_cast count
    _ ≤ ∑ _ ∈ R, η * (S.card : ℝ)^2 := Finset.sum_le_sum pointwise
    _ = R.card * (η * (S.card : ℝ)^2) := by simp
    _ ≤ k * (η * (S.card : ℝ)^2) := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
    _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right strict (by positivity)

end H2FixedRatio

#print axioms H2FixedRatio.sparse_palette
