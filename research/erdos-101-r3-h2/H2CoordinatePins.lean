import Mathlib

/-! Actual coordinate pin selection. A finite separating family of scalar
observations on a finite-dimensional motion space has a separating subfamily
of size at most its dimension. Pins remain members of the original family;
no generic linear combinations of observations are introduced. -/
namespace H2CoordinatePins
open scoped Classical
set_option maxHeartbeats 0

/-- Select actual input observations, rather than linear combinations. -/
theorem separating_subset {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (S : Finset ι)
    (observation : ι → Module.Dual K V)
    (separates : ∀ v:V, (∀ i∈S,observation i v=0) → v=0) :
    ∃ J : Finset ι, J⊆S ∧ J.card≤Module.finrank K V ∧
      ∀ v:V, (∀ i∈J,observation i v=0) → v=0 := by
  classical
  let values : Set (Module.Dual K V) := (S.image observation : Finset (Module.Dual K V))
  obtain ⟨T, inside, size, spans, independent⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K values
  have preimage (g : ↥T) : ∃ i∈S, observation i=g.val := by
    exact Finset.mem_image.mp (inside g.property)
  choose index belongs identifies using preimage
  let J : Finset ι := T.attach.image index
  have bound : T.card ≤ Module.finrank K V := by
    rw [size]
    exact (Submodule.finrank_le (Submodule.span K values)).trans_eq Subspace.dual_finrank_eq
  refine ⟨J,?_,?_,?_⟩
  · intro i hi
    obtain ⟨g,_hg,rfl⟩ := Finset.mem_image.mp hi
    exact belongs g
  · exact Finset.card_image_le.trans (by simpa using bound)
  · intro v zeros
    apply separates v
    have zeroSpan : Submodule.span K (T:Set (Module.Dual K V)) ≤
        LinearMap.ker (Module.Dual.eval K V v) := by
      apply Submodule.span_le.mpr
      intro g hg
      change g v=0
      let t : ↥T := ⟨g,hg⟩
      have hi : index t∈J := Finset.mem_image.mpr ⟨t,Finset.mem_attach _ _,rfl⟩
      have hz := zeros (index t) hi
      rw [identifies t] at hz
      exact hz
    intro i hi
    have member : observation i ∈ Submodule.span K (T:Set (Module.Dual K V)) := by
      rw [spans]
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    exact zeroSpan member

/-- Restrict to the actual kernel of the unpinned constraints. -/
theorem pin_kernel {K W Q ι : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] [AddCommGroup Q] [Module K Q]
    (constraints : W →ₗ[K] Q) (S : Finset ι) (observation : ι → Module.Dual K W)
    (separates : ∀ v:W, constraints v=0 → (∀ i∈S,observation i v=0) → v=0) :
    ∃ J : Finset ι, J⊆S ∧ J.card≤Module.finrank K (LinearMap.ker constraints) ∧
      ∀ v:W, constraints v=0 → (∀ i∈J,observation i v=0) → v=0 := by
  classical
  let restricted : ι → Module.Dual K (LinearMap.ker constraints) :=
    fun i => (observation i).comp (LinearMap.ker constraints).subtype
  have sep : ∀ v:LinearMap.ker constraints,
      (∀ i∈S,restricted i v=0) → v=0 := by
    intro v hv
    apply Subtype.ext
    exact separates v.val v.property hv
  obtain ⟨J,sub,size,valid⟩ := separating_subset S restricted sep
  refine ⟨J,sub,size,?_⟩
  intro v hc hv
  have hz := valid ⟨v,hc⟩ hv
  exact congrArg Subtype.val hz

/-- Stack all constraints with the selected actual scalar pins. -/
noncomputable def stack {K W Q ι : Type*} [Field K] [AddCommGroup W]
    [Module K W] [AddCommGroup Q] [Module K Q]
    (constraints : W →ₗ[K] Q) (observation : ι → Module.Dual K W) (J : Finset ι) :
    W →ₗ[K] Q × (↥J → K) :=
  constraints.prod (LinearMap.pi (fun i:↥J => observation i.val))

/-- A kernel-nullity bound is a bound on the number of actual coordinate pins
needed to make the stacked linear system injective. -/
theorem stacked_injective {K W Q ι : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] [AddCommGroup Q] [Module K Q]
    (constraints : W →ₗ[K] Q) (S : Finset ι) (observation : ι → Module.Dual K W)
    (separates : ∀ v:W, constraints v=0 → (∀ i∈S,observation i v=0) → v=0)
    (r : ℕ) (nullity : Module.finrank K (LinearMap.ker constraints)≤r) :
    ∃ J : Finset ι, J⊆S ∧ J.card≤r ∧ Function.Injective (stack constraints observation J) := by
  classical
  obtain ⟨J,sub,size,valid⟩ := pin_kernel constraints S observation separates
  refine ⟨J,sub,size.trans nullity,?_⟩
  intro x y he
  apply sub_eq_zero.mp
  apply valid (x-y)
  · have hc := congrArg Prod.fst he
    change constraints x=constraints y at hc
    simpa only [map_sub,sub_eq_zero] using hc
  · intro i hi
    have hc := congrArg (fun z : Q × (↥J → K) => z.2 ⟨i,hi⟩) he
    change observation i x=observation i y at hc
    simpa only [map_sub,sub_eq_zero] using hc

#print axioms separating_subset
#print axioms pin_kernel
#print axioms stacked_injective
end H2CoordinatePins

