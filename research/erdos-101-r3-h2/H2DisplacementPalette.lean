import H2KnownSums

/-! A condition on arbitrary real drawings, obtained from the restricted-sum
theorem in the accepted Erdős 101 R2.H2 proof by @ubuwaits.
Displacement-palette application by AI agents by Baris Ari. -/

namespace H2DisplacementPalette
open Erdos101.DivisionRatios Erdos101.ProjectiveSums EuclideanGeometry
open scoped Classical

private noncomputable def sumHits {E : Type*} [Add E] (A B D : Finset E) :
    Finset (E × E) := (A ×ˢ B).filter fun w => w.1 + w.2 ∈ D

private theorem mem_sumHits {E : Type*} [Add E] {A B D : Finset E} {w : E × E} :
    w ∈ sumHits A B D ↔ w ∈ A ×ˢ B ∧ w.1 + w.2 ∈ D := by
  simp only [sumHits, Finset.mem_filter]

private theorem linear_sum_palette {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℕ) (ε : ℝ) (positive : 0 < ε) : ∃ N : ℕ,
    ∀ A B D : Finset E, N ≤ A.card → B.card = A.card → D.card ≤ K*A.card →
      NoFiveCollinear (A : Set E) → ((sumHits A B D).card : ℝ) < ε*(A.card : ℝ)^2 := by
  classical
  let η := ε / ((K : ℝ) + 1)
  have ηpos : 0 < η := div_pos positive (by positivity)
  obtain ⟨N, sparse⟩ := sparse_restricted_sums (E := E) η ηpos
  refine ⟨max N 1, ?_⟩
  intro A B D large size budget cap
  have posA : (0 : ℝ) < A.card := by exact_mod_cast (le_max_right N 1).trans large
  have small (F : Finset E) (hF : F.card ≤ A.card) :
      ((sumHits A B F).card : ℝ) ≤ η*(A.card : ℝ)^2 :=
    (sparse A B F ((le_max_left N 1).trans large) size hF cap).le
  have bound (j : ℕ) (F : Finset E) (hF : F.card ≤ j*A.card) :
      ((sumHits A B F).card : ℝ) ≤ (j : ℝ)*(η*(A.card : ℝ)^2) := by
    induction j generalizing F with
    | zero =>
      have empty : F = ∅ := Finset.card_eq_zero.mp (by simpa using hF)
      simp [sumHits, empty]
    | succ j ih =>
      by_cases short : F.card ≤ A.card
      · have h : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
        exact (small F short).trans (by simpa using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ η*(A.card : ℝ)^2))
      obtain ⟨G, sub, gc⟩ := Finset.exists_subset_card_eq (le_of_not_ge short)
      have hrest : (F \ G).card ≤ j*A.card := by
        rw [Finset.card_sdiff_of_subset sub, gc, Nat.succ_mul] at *
        omega
      have cover : sumHits A B F ⊆ sumHits A B G ∪ sumHits A B (F \ G) := by
        intro w hw
        simp only [mem_sumHits, Finset.mem_union, Finset.mem_sdiff] at hw ⊢
        tauto
      have count : ((sumHits A B F).card : ℝ) ≤
          (sumHits A B G).card + (sumHits A B (F \ G)).card := by
        exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
      have hG := small G gc.le
      have hR := ih (F \ G) hrest
      push_cast
      nlinarith only [count, hG, hR]
  have strict : (K : ℝ)*η < ε := by
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ (K : ℝ)*(η*(A.card : ℝ)^2) := bound K D budget
    _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right strict (sq_pos_of_pos posA)

noncomputable def capturedLines (S : Finset ℝ²) (h : Height)
    (D : Finset (ℝ × ℝ²)) : Set (AffineSubspace ℝ ℝ²) :=
  {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
    L = line[ℝ,p,q] ∧ lift h p - lift h q ∈ D}

/-- Uniformly in a choice of homogeneous representative at each point,
a list of at most `K` times as many displacement vectors as points can
account for only a vanishing fraction of the exact four-point lines. -/
theorem sparse_lines (K : ℕ) (ε : ℝ) (positive : 0 < ε) : ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ (h : Height) (D : Finset (ℝ × ℝ²)), D.card ≤ K*S.card →
        ((capturedLines S h D).ncard : ℝ) < ε*(S.card : ℝ)^2 := by
  classical
  obtain ⟨N, sparse⟩ := linear_sum_palette (E := ℝ × ℝ²) K ε positive
  refine ⟨N, ?_⟩
  intro S large cap h D budget
  let A := S.image (lift h)
  let B := S.image (fun p => -(lift h p))
  have ac : A.card = S.card := Finset.card_image_of_injective _ (lift_injective h)
  have bc : B.card = S.card := Finset.card_image_of_injective _ (neg_injective.comp (lift_injective h))
  let unlift (v : ℝ × ℝ²) : ℝ² := v.1⁻¹ • v.2
  have back (p : ℝ²) : unlift (lift h p) = p := by simp [unlift, lift, smul_smul]
  let F := (sumHits A B D).image fun w => line[ℝ,unlift w.1,unlift (-w.2)]
  have covered : capturedLines S h D ⊆ (F : Set (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨_,p,hp,q,hq,_,rfl,hΔ⟩
    apply Finset.mem_image.mpr
    refine ⟨(lift h p,-lift h q), mem_sumHits.mpr ⟨?_,?_⟩, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩
    · simpa [sub_eq_add_neg] using hΔ
    · simp [back]
  have count : ((capturedLines S h D).ncard : ℝ) ≤ (sumHits A B D).card := by
    apply Nat.cast_le.mpr
    calc
      _ ≤ (F : Set (AffineSubspace ℝ ℝ²)).ncard := Set.ncard_le_ncard covered F.finite_toSet
      _ = F.card := Set.ncard_coe_finset _
      _ ≤ _ := Finset.card_image_le
  rw [← ac] at large budget ⊢
  exact count.trans_lt (sparse A B D large (bc.trans ac.symm) budget (lift_no_five cap h))

#print axioms sparse_lines

end H2DisplacementPalette
