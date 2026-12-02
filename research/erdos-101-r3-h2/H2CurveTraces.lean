import Mathlib

/-! Counting the traces of polynomial zero sets after lifting points to their monomials. -/

open scoped BigOperators

namespace H2CurveTraces

/-- A trace of a nonzero linear form on a finite list of feature vectors
is determined by fewer vectors than the dimension of the space. -/
theorem finite_family_of_traces {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (P : Finset I) (feature : I → V) :
    ∃ traces : Finset (Finset I),
      traces.card ≤ ∑ j ∈ Finset.range (Module.finrank K V), P.card.choose j ∧
      ∀ f : V →ₗ[K] K, f ≠ 0 →
        ∃ trace ∈ traces, ∀ i, i ∈ trace ↔ i ∈ P ∧ f (feature i) = 0 := by
  classical
  let U := P.image feature
  let sizes := Finset.range (Module.finrank K V)
  let candidates := sizes.biUnion fun j => U.powersetCard j
  let recover (t : Finset V) := P.filter fun i => feature i ∈ Submodule.span K (t : Set V)
  refine ⟨candidates.image recover, ?_, ?_⟩
  · calc
      _ ≤ candidates.card := Finset.card_image_le
      _ ≤ ∑ j ∈ sizes, (U.powersetCard j).card := Finset.card_biUnion_le
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_choose j Finset.card_image_le
  · intro f nonzero
    let points := P.filter fun i => f (feature i) = 0
    let zeroVectors := points.image feature
    obtain ⟨t, inside, rank, spans, _⟩ :=
      Submodule.exists_finset_span_eq_linearIndepOn K (zeroVectors : Set V)
    have inKernel : Submodule.span K (zeroVectors : Set V) ≤ f.ker := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact (Finset.mem_filter.mp hi).2
    have proper : f.ker < (⊤ : Submodule K V) :=
      lt_top_iff_ne_top.mpr (fun top => nonzero (LinearMap.ker_eq_top.mp top))
    have kernelRank : Module.finrank K f.ker < Module.finrank K V := by
      simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt proper
    have short : t.card < Module.finrank K V := by
      rw [rank]
      exact (Submodule.finrank_mono inKernel).trans_lt kernelRank
    have inImage : t ⊆ U := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (inside hv))
      exact Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩
    have candidate : t ∈ candidates := by
      apply Finset.mem_biUnion.mpr
      exact ⟨t.card, Finset.mem_range.mpr short, Finset.mem_powersetCard.mpr ⟨inImage, rfl⟩⟩
    refine ⟨recover t, Finset.mem_image.mpr ⟨t, candidate, rfl⟩, ?_⟩
    intro i
    simp only [recover, Finset.mem_filter, spans]
    constructor
    · rintro ⟨mem, belongs⟩
      exact ⟨mem, inKernel belongs⟩
    · rintro ⟨mem, zero⟩
      refine ⟨mem, Submodule.subset_span ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem, zero⟩, rfl⟩

open Matrix Module in
/-- A short matrix of rows over the smaller field has a nonzero annihilator
over that field, also annihilating the span of the rows over the larger field. -/
theorem annihilator_from_row_field {K L : Type*} [Field K] [Field L]
    (embed : K →+* L) {m r : ℕ} (rows : Matrix (Fin m) (Fin r) K) (short : m < r) :
    ∃ coeff : Fin r → K, (fun j => embed (coeff j)) ≠ 0 ∧
      ∀ row ∈ Submodule.span L (Set.range fun i => fun j => embed (rows i j)),
        (fun j => embed (coeff j)) ⬝ᵥ row = 0 := by
  have rankSum := rows.mulVecLin.finrank_range_add_finrank_ker
  have imageBound := (LinearMap.range rows.mulVecLin).finrank_le
  simp only [finrank_pi, Fintype.card_fin] at rankSum imageBound
  have kernelNontrivial : rows.mulVecLin.ker ≠ ⊥ := by
    intro zero
    rw [zero, finrank_bot] at rankSum
    omega
  obtain ⟨coeff, inKernel, nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernelNontrivial
  refine ⟨coeff, ?_, ?_⟩
  · intro vanishes
    apply nonzero
    funext j
    apply embed.injective
    simpa using congrFun vanishes j
  · let f := dotProductBilin L L (fun j => embed (coeff j))
    have annihilates : Submodule.span L (Set.range fun i => fun j => embed (rows i j)) ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have eq : rows i ⬝ᵥ coeff = 0 := congrFun (LinearMap.mem_ker.mp inKernel) i
      change (fun j => embed (coeff j)) ⬝ᵥ (fun j => embed (rows i j)) = 0
      rw [dotProduct_comm]
      calc
        _ = embed (rows i ⬝ᵥ coeff) :=
          (embed.map_dotProduct (fun j => rows i j) coeff).symm
        _ = 0 := by rw [eq, map_zero]
    intro row inSpan
    exact annihilates inSpan

/-- At most a bounded number in each good fibre, and the full fibre bound
at each exceptional base point. -/
theorem count_with_exceptional_fibres {A B : Type*} (base : Finset A)
    (values : Finset B) (exceptional : Finset A) (rel : A → B → Prop)
    [∀ a, DecidablePred (rel a)] (bound : ℕ)
    (good : ∀ a ∈ base, a ∉ exceptional → (values.filter (rel a)).card ≤ bound) :
    ((base ×ˢ values).filter (fun p => rel p.1 p.2)).card ≤
      base.card * bound + exceptional.card * values.card := by
  classical
  let fibre (a : A) := {a} ×ˢ values.filter (rel a)
  have split : ((base ×ˢ values).filter (fun p => rel p.1 p.2)) =
      base.biUnion fibre := by
    ext ⟨a, b⟩
    simp [fibre, and_assoc]
  rw [split]
  calc
    _ ≤ ∑ a ∈ base, (fibre a).card := Finset.card_biUnion_le
    _ = ∑ a ∈ base, (values.filter (rel a)).card := by simp [fibre]
    _ ≤ _ := by
      rw [← Finset.sum_filter_add_sum_filter_not base (· ∉ exceptional)]
      apply add_le_add
      · calc
          _ ≤ ∑ _ ∈ base.filter (· ∉ exceptional), bound :=
            Finset.sum_le_sum fun a ha => good a (Finset.mem_filter.mp ha).1
              (Finset.mem_filter.mp ha).2
          _ ≤ _ := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Finset.card_filter_le ..)
      · calc
          _ ≤ ∑ _ ∈ base.filter (fun a => ¬ a ∉ exceptional), values.card :=
            Finset.sum_le_sum fun _ _ => Finset.card_filter_le ..
          _ ≤ _ := by
            rw [Finset.sum_const, smul_eq_mul]
            apply Nat.mul_le_mul_right
            apply Finset.card_le_card
            intro a ha
            simpa using (Finset.mem_filter.mp ha).2

open scoped Classical in
/-- A nontrivial bilinear test has few zero pairs when every proper
linear section of either feature set is small. -/
theorem bilinear_zero_pairs {K V W A B : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (X : Finset A) (Y : Finset B) (u : A → V) (v : B → W)
    (F : V →ₗ[K] W →ₗ[K] K) (capX capY : ℕ)
    (left : ∀ f : V →ₗ[K] K, (∃ a ∈ X, f (u a) ≠ 0) →
      (X.filter fun a => f (u a) = 0).card ≤ capX)
    (right : ∀ f : W →ₗ[K] K, (∃ b ∈ Y, f (v b) ≠ 0) →
      (Y.filter fun b => f (v b) = 0).card ≤ capY)
    (witness : ∃ a ∈ X, ∃ b ∈ Y, F (u a) (v b) ≠ 0) :
    ((X ×ˢ Y).filter fun p => F (u p.1) (v p.2) = 0).card ≤
      X.card * capY + capX * Y.card := by
  classical
  obtain ⟨a₀, ha₀, b₀, hb₀, nonzero⟩ := witness
  let exceptional := X.filter fun a => F (u a) (v b₀) = 0
  have few : exceptional.card ≤ capX := left (F.flip (v b₀)) ⟨a₀, ha₀, nonzero⟩
  have good (a : A) (ha : a ∈ X) (notExceptional : a ∉ exceptional) :
      (Y.filter fun b => F (u a) (v b) = 0).card ≤ capY := by
    apply right (F (u a))
    refine ⟨b₀, hb₀, ?_⟩
    exact fun zero => notExceptional (Finset.mem_filter.mpr ⟨ha, zero⟩)
  calc
    _ ≤ X.card * capY + exceptional.card * Y.card :=
      count_with_exceptional_fibres X Y exceptional (fun a b => F (u a) (v b) = 0)
        capY good
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _

#print axioms finite_family_of_traces
#print axioms annihilator_from_row_field
#print axioms count_with_exceptional_fibres
#print axioms bilinear_zero_pairs

end H2CurveTraces
