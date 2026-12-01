import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases

/-!
On the projective line of a quadratic finite-field extension, Frobenius fixes
the rational points and swaps the remaining points in pairs. Multiplication by
norm-one units gives a cyclic subgroup of SL₂ containing the scalar centre.
Quotienting by this centre gives the torus in PSL₂. Each nonidentity element
of the torus fixes precisely one conjugate pair over the quadratic extension.

AI agents by Baris Ari
-/

open scoped Matrix MatrixGroups LinearAlgebra.Projectivization
open Polynomial

namespace FrobeniusPSL2.Nonsplit

variable (K E : Type*) [Field K] [Field E] [Algebra K E]

section Frobenius

/-- The affine chart of the projective line with its point at infinity. -/
abbrev Line := Option E

/-- In affine coordinates, the rational points are the base-field image and infinity. -/
def rationalPoint : Line E → Prop
  | none => True
  | some x => x ∈ Set.range (algebraMap K E)

variable [Fintype K]

/-- The roots of X^q − X in E are exactly the image of K. -/
theorem pow_card_eq_self_iff (x : E) :
    x ^ Fintype.card K = x ↔ x ∈ Set.range (algebraMap K E) := by
  let p : K[X] := X ^ Fintype.card K - X
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hsplit : (p.map (algebraMap K K)).Splits :=
    (FiniteField.isSplittingField_sub K K).splits
  have hroot (y : E) : y ∈ p.rootSet E ↔ y ^ Fintype.card K = y := by
    simp [mem_rootSet_of_ne hp, p, sub_eq_zero]
  have hall (y : K) : y ∈ p.rootSet K := by
    simp [mem_rootSet_of_ne hp, p, FiniteField.pow_card]
  rw [← hroot, ← hsplit.image_rootSet_algebraMap (B := E)]
  simp [Set.eq_univ_of_forall hall]

/-- A rational element is its own unique Frobenius preimage. -/
private theorem eq_of_eq_frobenius {r : K} {x : E}
    (he : algebraMap K E r = x ^ Fintype.card K) : algebraMap K E r = x :=
  (FiniteField.frobeniusAlgHom K E).injective
    (((FiniteField.frobeniusAlgHom K E).commutes r).trans he)

variable [Fintype E]

/-- The q-power Frobenius on the quadratic extension squares to the identity. -/
private theorem frobenius_involutive (h : Module.finrank K E = 2) :
    Function.Involutive (fun x : E => x ^ Fintype.card K) := by
  intro x
  change (x ^ Fintype.card K) ^ Fintype.card K = x
  rw [← pow_mul, ← pow_two, ← h, ← Module.card_eq_pow_finrank, FiniteField.pow_card]

/-- Frobenius acts on the affine chart by the q-th power and fixes infinity. -/
def frobeniusLine (h : Module.finrank K E = 2) : Equiv.Perm (Line E) :=
  ((frobenius_involutive K E h).toPerm _).optionCongr

/-- A point is fixed by Frobenius exactly when it is rational. -/
theorem frobeniusLine_fixed_iff (h : Module.finrank K E = 2) (x : Line E) :
    frobeniusLine K E h x = x ↔ rationalPoint K E x := by
  cases x with
  | none => simp [frobeniusLine, rationalPoint]
  | some x => simpa [frobeniusLine, rationalPoint] using pow_card_eq_self_iff K E x

/-- The q + 1 rational projective points are the fixed points of Frobenius. -/
theorem card_fixedPoints (h : Module.finrank K E = 2) :
    Nat.card (Function.fixedPoints (frobeniusLine K E h)) = Fintype.card K + 1 := by
  let f : Line K → Line E := Option.map (algebraMap K E)
  have hf : Function.Injective f := Option.map_injective (algebraMap K E).injective
  have hr : Set.range f = Function.fixedPoints (frobeniusLine K E h) := by
    ext x
    rw [Function.mem_fixedPoints, Function.IsFixedPt, frobeniusLine_fixed_iff]
    cases x <;> simp [f, Set.mem_range, Option.exists, rationalPoint]
  rw [← hr, Nat.card_congr (Equiv.ofInjective f hf).symm, Nat.card_eq_fintype_card,
    Fintype.card_option]

/-- The nontrivial Frobenius cycles are unordered pairs of conjugate points. -/
theorem frobeniusLine_cycleType (h : Module.finrank K E = 2) [DecidableEq E] :
    (frobeniusLine K E h).cycleType =
      Multiset.replicate (Fintype.card K * (Fintype.card K - 1) / 2) 2 := by
  let σ := frobeniusLine K E h
  have hσ : σ ^ 2 = 1 := by
    apply Equiv.ext
    intro x
    change σ (σ x) = x
    cases x with
    | none => rfl
    | some x => exact congrArg some (frobenius_involutive K E h x)
  have ht := Equiv.Perm.cycleType_of_pow_prime_eq_one hσ
  have hfix := σ.card_fixedPoints
  rw [← Nat.card_eq_fintype_card, card_fixedPoints K E h, Fintype.card_option,
    Module.card_eq_pow_finrank (K := K) (V := E), h, ht, Multiset.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hfix
  change σ.cycleType = _
  rw [ht]
  congr 1
  have hsq : Fintype.card K ^ 2 - Fintype.card K =
      Fintype.card K * (Fintype.card K - 1) := by
    rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
  omega

end Frobenius

section Torus

/-- The norm-one subgroup of the multiplicative group of the quadratic extension. -/
noncomputable abbrev normOne : Subgroup Eˣ := (Units.map (Algebra.norm K (S := E))).ker

/-- The finite-field norm in a quadratic extension is the (q + 1)-st power. -/
theorem algebraMap_norm_eq_pow [Finite K] [Finite E] (h : Module.finrank K E = 2) (x : E) :
    algebraMap K E (Algebra.norm K x) = x ^ (Nat.card K + 1) := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [FiniteField.algebraMap_norm_eq_pow, Module.natCard_eq_pow_finrank (K := K), h]
  congr 1
  have hfactor : Nat.card K ^ 2 - 1 = (Nat.card K + 1) * (Nat.card K - 1) := by
    simpa using Nat.sq_sub_sq (Nat.card K) 1
  rw [hfactor, Nat.mul_div_cancel _ (by omega : 0 < Nat.card K - 1)]

/-- The norm-one subgroup has order q + 1 because the norm on units is surjective. -/
theorem card_normOne [Finite K] [Finite E] (h : Module.finrank K E = 2) :
    Nat.card (normOne K E) = Nat.card K + 1 := by
  let f := Units.map (Algebra.norm K (S := E))
  have hr : f.range = ⊤ := MonoidHom.range_eq_top.mpr (FiniteField.unitsMap_norm_surjective K E)
  have hp := f.ker.card_mul_index
  rw [Subgroup.index_ker, hr, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_units,
    Nat.card_units, Module.natCard_eq_pow_finrank (K := K) (V := E), h] at hp
  have hfactor : Nat.card K ^ 2 - 1 = (Nat.card K + 1) * (Nat.card K - 1) := by
    simpa using Nat.sq_sub_sq (Nat.card K) 1
  rw [hfactor] at hp
  exact Nat.eq_of_mul_eq_mul_right (by have := (Finite.one_lt_card : 1 < Nat.card K); omega) hp

/-- A norm-one unit acts by a determinant-one multiplication matrix in any basis. -/
noncomputable def normOneSL (b : Module.Basis (Fin 2) K E) : normOne K E →* SL(2, K) where
  toFun u := ⟨Algebra.leftMulMatrix b (u.1 : E), by
    rw [← Algebra.norm_eq_matrix_det]
    exact congrArg Units.val u.property⟩
  map_one' := Subtype.ext (map_one (Algebra.leftMulMatrix b))
  map_mul' u v := Subtype.ext (map_mul (Algebra.leftMulMatrix b) (u.1 : E) (v.1 : E))

/-- The image of the norm-one representation in the actual Mathlib group PSL₂. -/
noncomputable def normOnePSL (b : Module.Basis (Fin 2) K E) : normOne K E →* PSL(2, K) :=
  (QuotientGroup.mk' _).comp (normOneSL K E b)

/-- The projective norm-one image is the torus associated to the multiplication basis. -/
noncomputable def torus (b : Module.Basis (Fin 2) K E) : Subgroup PSL(2, K) :=
  (normOnePSL K E b).range

/-- Left multiplication on the extension is faithful. -/
theorem normOneSL_injective (b : Module.Basis (Fin 2) K E) :
    Function.Injective (normOneSL K E b) := by
  intro u v huv
  exact Subtype.ext (Units.ext (Algebra.leftMulMatrix_injective b (congrArg Subtype.val huv)))

/-- The SL₂ image contains every scalar matrix in the centre. -/
theorem center_le_range_normOneSL (b : Module.Basis (Fin 2) K E) :
    Subgroup.center (SL(2, K)) ≤ (normOneSL K E b).range := by
  intro g hg
  obtain ⟨r, hr, heq⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  simp only [Fintype.card_fin] at hr
  have hn : Algebra.norm K (algebraMap K E r) = 1 := by
    rw [Algebra.norm_algebraMap, Module.finrank_eq_card_basis b, Fintype.card_fin, hr]
  have hne : r ≠ 0 := fun hz => by simp [hz] at hr
  let u : Eˣ := Units.mk0 (algebraMap K E r) ((map_ne_zero (algebraMap K E)).2 hne)
  refine ⟨⟨u, Units.ext hn⟩, Subtype.ext ?_⟩
  exact ((Algebra.leftMulMatrix b).commutes r).trans heq

/-- Passing to PSL₂ kills precisely the centre already contained in the SL₂ image. -/
theorem card_projective_kernel [Finite K] (b : Module.Basis (Fin 2) K E) :
    Nat.card (normOnePSL K E b).ker = (Nat.card K - 1).gcd 2 := by
  let f := normOneSL K E b
  let Z := Subgroup.center (SL(2, K))
  have hk : (normOnePSL K E b).ker = Z.comap f := by
    ext u
    change (f u : PSL(2, K)) = 1 ↔ f u ∈ Z
    exact QuotientGroup.eq_one_iff (f u)
  let e := (Z.comap f).equivMapOfInjective f (normOneSL_injective K E b)
  have hm : (Z.comap f).map f = Z := Subgroup.map_comap_eq_self (center_le_range_normOneSL K E b)
  rw [hk, Nat.card_congr e.toEquiv, hm,
    Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 2)).toEquiv,
    Fintype.card_fin]
  change Nat.card (powMonoidHom 2 : Kˣ →* Kˣ).ker = _
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units]

/-- The cyclic torus in PSL₂ has order (q + 1)/gcd(q − 1, 2). -/
theorem card_torus [Finite K] [Finite E] (b : Module.Basis (Fin 2) K E) :
    Nat.card (torus K E b) = (Nat.card K + 1) / (Nat.card K - 1).gcd 2 := by
  have hp := (normOnePSL K E b).ker.card_mul_index
  rw [Subgroup.index_ker, card_projective_kernel K E b,
    card_normOne K E (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin])] at hp
  change Nat.card (normOnePSL K E b).range = _
  rw [← hp, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_right _ (by decide))]

/-- The number of nth roots of unity in the PSL₂ nonsplit torus is the indicated gcd. -/
theorem card_torus_roots [Finite K] [Finite E] (b : Module.Basis (Fin 2) K E) (n : ℕ) :
    Nat.card {g : torus K E b // g ^ n = 1} =
      n.gcd ((Nat.card K + 1) / (Nat.card K - 1).gcd 2) := by
  let T := torus K E b
  let f := normOnePSL K E b
  let : IsCyclic T := isCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : CommGroup T := IsCyclic.commGroup
  change Nat.card (powMonoidHom n : T →* T).ker = _
  rw [IsCyclic.card_powMonoidHom_ker, card_torus K E b, Nat.gcd_comm]

end Torus

section Eigenlines

/-- Every nonrational slope, together with 1, is a basis of the quadratic extension. -/
theorem exists_slopeBasis (h : Module.finrank K E = 2) {x : E}
    (hx : x ∉ Set.range (algebraMap K E)) :
    ∃ b : Module.Basis (Fin 2) K E, b 0 = x ∧ b 1 = 1 := by
  have hi : LinearIndependent K (![x, 1] : Fin 2 → E) := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, fun a ha => hx ⟨a, ?_⟩⟩
    simpa [Algebra.smul_def] using ha
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp [h])
  exact ⟨b, by simp [b], by simp [b]⟩

/-- The affine projective point with row representative (x, 1). -/
def slopePoint (x : E) : ℙ E (Fin 2 → E) :=
  Projectivization.mk E ![x, 1] (fun h => one_ne_zero (congrFun h 1))

/-- A multiplication matrix is determined by its action on the basis vectors. -/
private theorem leftMulMatrix_eq_iff (b : Module.Basis (Fin 2) K E) (eig : E)
    (A : Matrix (Fin 2) (Fin 2) K) :
    Algebra.leftMulMatrix b eig = A ↔ ∀ j, ∑ i, A i j • b i = eig * b j := by
  constructor
  · rintro rfl j
    simpa only [Algebra.leftMulMatrix_eq_repr_mul] using b.sum_repr (eig * b j)
  · intro h
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, ← h j]
    fin_cases i <;> simp

/-- The image in SL₂ fixes a slope exactly when it acts by field multiplication in that basis. -/
private theorem mem_range_normOneSL_iff (b : Module.Basis (Fin 2) K E) (g : SL(2, K)) :
    g ∈ (normOneSL K E b).range ↔
      ∃ eig : E, ∀ j, ∑ i, g.1 i j • b i = eig * b j := by
  constructor
  · rintro ⟨u, ⟨⟩⟩
    exact ⟨u.1, (leftMulMatrix_eq_iff K E b u.1 _).mp rfl⟩
  · rintro ⟨eig, heig⟩
    have hm := (leftMulMatrix_eq_iff K E b eig g.1).mpr heig
    have hn : Algebra.norm K eig = 1 := by rw [Algebra.norm_eq_matrix_det b, hm, g.2]
    have hne : eig ≠ 0 := (Algebra.norm_ne_zero_iff_of_basis b).mp (hn ▸ one_ne_zero)
    exact ⟨⟨Units.mk0 eig hne, Units.ext hn⟩, Subtype.ext hm⟩

/-- A projective class lies in the torus exactly when any chosen lift lies in the SL₂ image. -/
theorem mk_mem_torus_iff (b : Module.Basis (Fin 2) K E) (g : SL(2, K)) :
    (g : PSL(2, K)) ∈ torus K E b ↔ g ∈ (normOneSL K E b).range := by
  let π := QuotientGroup.mk' (Subgroup.center SL(2, K))
  let H := (normOneSL K E b).range
  have hZ : π.ker ≤ H := by
    rw [QuotientGroup.ker_mk']
    exact center_le_range_normOneSL K E b
  change g ∈ ((π.comp (normOneSL K E b)).range.comap π) ↔ g ∈ H
  rw [MonoidHom.range_comp, Subgroup.comap_map_eq_self hZ]

/-- The torus is the stabiliser of a nonrational slope for the row action after scalar extension. -/
theorem mk_mem_torus_iff_fixesSlope (b : Module.Basis (Fin 2) K E) (g : SL(2, K))
    (x : E) (hb₀ : b 0 = x) (hb₁ : b 1 = 1) :
    (g : PSL(2, K)) ∈ torus K E b ↔
      (Matrix.SpecialLinearGroup.map (algebraMap K E) g).transpose • slopePoint E x =
        slopePoint E x := by
  have hb : (b : Fin 2 → E) = ![x, 1] := by
    funext j
    fin_cases j
    · exact hb₀
    · exact hb₁
  rw [mk_mem_torus_iff, mem_range_normOneSL_iff]
  unfold slopePoint
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  simp only [← hb, funext_iff]
  apply exists_congr
  intro eig
  exact forall_congr' fun j => by
    change (∑ i, g.1 i j • b i = eig * b j) ↔
      eig * b j = ∑ i, algebraMap K E (g.1 i j) * b i
    simp only [Algebra.smul_def]
    exact eq_comm

/-- The quadratic whose roots are the finite fixed slopes of the row action. -/
noncomputable def slopePolynomial (g : SL(2, K)) : K[X] :=
  C (g.1 0 1) * X ^ 2 + C (g.1 1 1 - g.1 0 0) * X - C (g.1 1 0)

/-- For the row action, fixing a finite point is a quadratic equation in its slope. -/
theorem fixesSlope_iff (g : SL(2, K)) (x : E) :
    (Matrix.SpecialLinearGroup.map (algebraMap K E) g).transpose • slopePoint E x =
      slopePoint E x ↔ aeval x (slopePolynomial K g) = 0 := by
  unfold slopePoint
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  simp only [funext_iff, Fin.forall_fin_two]
  change (∃ eig : E, eig * x = (∑ i, algebraMap K E (g.1 i 0) * ![x, 1] i) ∧
    eig * 1 = (∑ i, algebraMap K E (g.1 i 1) * ![x, 1] i)) ↔ _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    slopePolynomial, map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X]
  constructor
  · rintro ⟨eig, he, rfl⟩
    linear_combination he
  · intro he
    exact ⟨_, by linear_combination he, rfl⟩

/-- The fixed-slope polynomial of a nonidentity projective class is nonzero. -/
private theorem slopePolynomial_ne_zero (g : SL(2, K)) (hg : (g : PSL(2, K)) ≠ 1) :
    slopePolynomial K g ≠ 0 := by
  intro hp
  have hcoeff (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) hp
  have hb := hcoeff 2
  have hc := hcoeff 0
  have hd := hcoeff 1
  simp [slopePolynomial, coeff_add, coeff_sub, sub_eq_zero] at hb hc hd
  apply hg
  apply (QuotientGroup.eq_one_iff g).mpr
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨g.1 0 0, ?_, ?_⟩
  · have hdet : g.1.det = 1 := g.2
    rw [Matrix.det_fin_two, hb, zero_mul, sub_zero, hd] at hdet
    simpa only [Fintype.card_fin, pow_two] using hdet
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, hb, hc, hd]

/-- There are no affine fixed points besides the conjugates of any nonrational fixed slope. -/
theorem fixesSlope_pair [Fintype K] [Finite E]
    (g : SL(2, K)) (hg : (g : PSL(2, K)) ≠ 1) (x : E)
    (hx : x ∉ Set.range (algebraMap K E))
    (hfix : (Matrix.SpecialLinearGroup.map (algebraMap K E) g).transpose • slopePoint E x =
      slopePoint E x) :
    {y : E | (Matrix.SpecialLinearGroup.map (algebraMap K E) g).transpose • slopePoint E y =
      slopePoint E y} = {x, x ^ Fintype.card K} := by
  let p := slopePolynomial K g
  have hp : p ≠ 0 := slopePolynomial_ne_zero K g hg
  have hr (y : E) : y ∈ p.rootSet E ↔
      (Matrix.SpecialLinearGroup.map (algebraMap K E) g).transpose • slopePoint E y =
        slopePoint E y := (mem_rootSet_of_ne hp).trans (fixesSlope_iff K E g y).symm
  have hroot := (hr x).mpr hfix
  have hconj : x ^ Fintype.card K ∈ p.rootSet E := by
    rw [mem_rootSet_of_ne hp] at hroot ⊢
    change aeval (FiniteField.frobeniusAlgHom K E x) p = 0
    rw [aeval_algHom_apply, hroot, map_zero]
  have hne : x ≠ x ^ Fintype.card K := fun he => hx ((pow_card_eq_self_iff K E x).mp he.symm)
  have hdeg : p.natDegree ≤ 2 := by
    simp only [p, slopePolynomial, sub_eq_add_neg, ← C_neg]
    exact natDegree_quadratic_le
  have hs : ({x, x ^ Fintype.card K} : Set E) = p.rootSet E := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · exact Set.insert_subset hroot (Set.singleton_subset_iff.mpr hconj)
    · rw [Set.ncard_pair hne]
      exact (p.ncard_rootSet_le E).trans hdeg
  ext y
  exact (hr y).symm.trans (hs ▸ Iff.rfl)

end Eigenlines

section Counting

/-- The nonrational finite slopes of the quadratic projective line. -/
abbrev NonrationalSlope := {x : E // x ∉ Set.range (algebraMap K E)}

/-- The torus attached to a nonrational slope, using its basis (x, 1). -/
noncomputable def slopeTorus (h : Module.finrank K E = 2) (x : NonrationalSlope K E) :
    Subgroup PSL(2, K) :=
  torus K E (exists_slopeBasis K E h x.property).choose

/-- In any lift, membership in the slope torus is the projective fixed-point condition. -/
theorem mk_mem_slopeTorus_iff (h : Module.finrank K E = 2) (x : NonrationalSlope K E)
    (g : SL(2, K)) :
    (g : PSL(2, K)) ∈ slopeTorus K E h x ↔
      (Matrix.SpecialLinearGroup.map (algebraMap K E) g).transpose • slopePoint E x =
        slopePoint E x := by
  have hb := (exists_slopeBasis K E h x.property).choose_spec
  exact mk_mem_torus_iff_fixesSlope K E _ g x hb.1 hb.2

/-- A nonidentity lift has a nonrational fixed slope exactly when it has no rational
fixed point. The upper-right entry of the lift tests the point at infinity in the row action. -/
theorem exists_mem_slopeTorus_iff [Fintype K] [Finite E] (h : Module.finrank K E = 2)
    (g : SL(2, K)) (hg : (g : PSL(2, K)) ≠ 1) :
    (∃ x, (g : PSL(2, K)) ∈ slopeTorus K E h x) ↔
      g.1 0 1 ≠ 0 ∧ ∀ r : K, ¬ (slopePolynomial K g).IsRoot r := by
  let p := slopePolynomial K g
  have hp : p ≠ 0 := slopePolynomial_ne_zero K g hg
  have hroot (y : E) (hy : y ∉ Set.range (algebraMap K E)) :
      (g : PSL(2, K)) ∈ slopeTorus K E h ⟨y, hy⟩ ↔ y ∈ p.rootSet E :=
    (mk_mem_slopeTorus_iff K E h ⟨y, hy⟩ g).trans
      ((fixesSlope_iff K E g y).trans (mem_rootSet_of_ne hp).symm)
  constructor
  · rintro ⟨x, hx⟩
    have hpair := fixesSlope_pair K E g hg x x.property
      ((mk_mem_slopeTorus_iff K E h x g).mp hx)
    have hpair' : p.rootSet E = {(x : E), (x : E) ^ Fintype.card K} := by
      rw [← hpair]
      ext y
      exact (mem_rootSet_of_ne hp).trans (fixesSlope_iff K E g y).symm
    have hne : (x : E) ≠ (x : E) ^ Fintype.card K := fun he =>
      x.property ((pow_card_eq_self_iff K E x).mp he.symm)
    refine ⟨fun hb => ?_, fun r hr => ?_⟩
    · have hd : p.natDegree ≤ 1 := by
        simp only [p, slopePolynomial, hb, map_zero, zero_mul, zero_add, sub_eq_add_neg, ← C_neg]
        exact natDegree_linear_le
      have hn := (p.ncard_rootSet_le E).trans hd
      rw [hpair', Set.ncard_pair hne] at hn
      omega
    · have hc : algebraMap K E r ∈ p.rootSet E := by
        rw [mem_rootSet_of_ne hp, aeval_algebraMap_apply_eq_algebraMap_eval, hr, map_zero]
      rw [hpair', Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with he | he
      · exact x.property ⟨r, he⟩
      · exact x.property ⟨r, eq_of_eq_frobenius K E he⟩
  · rintro ⟨hb, hno⟩
    have hd : p.natDegree = 2 := by
      simp only [p, slopePolynomial, sub_eq_add_neg, ← C_neg]
      exact natDegree_quadratic hb
    let : Fact (Irreducible p) := ⟨irreducible_of_degree_le_three_of_not_isRoot (by simp [hd]) hno⟩
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (K := AdjoinRoot p) (L := E)
      (by rw [show Module.finrank K (AdjoinRoot p) = p.natDegree from
        finrank_quotient_span_eq_natDegree, hd, h])
    let y := f (AdjoinRoot.root p)
    have hy : aeval y p = 0 := AdjoinRoot.aeval_algHom_eq_zero p f
    have hn : y ∉ Set.range (algebraMap K E) := by
      rintro ⟨r, hr⟩
      exact hno r (isRoot_of_aeval_algebraMap_eq_zero (hr.symm ▸ hy))
    exact ⟨⟨y, hn⟩, (hroot y hn).mpr ((mem_rootSet_of_ne hp).mpr hy)⟩

/-- The projective point with row representative (1, 0). -/
def infinityPoint : ℙ K (Fin 2 → K) :=
  Projectivization.mk K ![1, 0] (fun he => one_ne_zero (congrFun he 0))

/-- The affine chart and the point at infinity cover Mathlib's projective line. -/
theorem projectiveChart_surjective :
    Function.Surjective (fun x : Line K => x.elim (infinityPoint K) (slopePoint K)) := by
  intro P
  let v := P.rep
  rcases eq_or_ne (v 1) 0 with hv | hv
  · refine ⟨none, ?_⟩
    change infinityPoint K = P
    rw [← Projectivization.mk_rep P, infinityPoint, eq_comm, Projectivization.mk_eq_mk_iff']
    refine ⟨v 0, ?_⟩
    change (v 0 • (![1, 0] : Fin 2 → K)) = v
    funext j
    fin_cases j <;> simp [hv]
  · refine ⟨some (v 0 / v 1), ?_⟩
    change slopePoint K (v 0 / v 1) = P
    rw [← Projectivization.mk_rep P, slopePoint, eq_comm, Projectivization.mk_eq_mk_iff']
    refine ⟨v 1, ?_⟩
    change (v 1 • (![v 0 / v 1, 1] : Fin 2 → K)) = v
    funext j
    fin_cases j
    · change v 1 * (v 0 / v 1) = v 0
      rw [mul_comm, div_mul_cancel₀ _ hv]
    · simp

/-- Fixing the point at infinity in the row action is an off-diagonal vanishing condition. -/
private theorem fixesInfinity_iff (g : SL(2, K)) :
    g.transpose • infinityPoint K = infinityPoint K ↔ g.1 0 1 = 0 := by
  unfold infinityPoint
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  simp only [funext_iff, Fin.forall_fin_two]
  change (∃ eig : K, eig * 1 = (∑ i, g.1 i 0 * ![1, 0] i) ∧
    eig * 0 = (∑ i, g.1 i 1 * ![1, 0] i)) ↔ _
  simp [Fin.sum_univ_two, eq_comm]

/-- The nonsplit class consists exactly of nonidentity projective matrices with no
fixed rational projective point, stated on the transpose of any SL₂ representative. -/
theorem exists_mem_slopeTorus_iff_no_rational_fixedPoint [Fintype K] [Finite E]
    (h : Module.finrank K E = 2) (g : SL(2, K)) (hg : (g : PSL(2, K)) ≠ 1) :
    (∃ x, (g : PSL(2, K)) ∈ slopeTorus K E h x) ↔
      ∀ P : ℙ K (Fin 2 → K), g.transpose • P ≠ P := by
  have hfinite (x : K) : g.transpose • slopePoint K x = slopePoint K x ↔
      (slopePolynomial K g).IsRoot x := by
    have hm : Matrix.SpecialLinearGroup.map (RingHom.id K) g = g := Subtype.ext rfl
    simpa [hm, IsRoot, aeval_def] using fixesSlope_iff K K g x
  rw [exists_mem_slopeTorus_iff K E h g hg]
  constructor
  · intro ⟨hinfty, haffine⟩ P
    obtain ⟨(_ | x), rfl⟩ := projectiveChart_surjective K P
    · exact fun hp => hinfty ((fixesInfinity_iff K g).mp hp)
    · exact fun hp => haffine x ((hfinite x).mp hp)
  · intro hnone
    exact ⟨fun hz => hnone (infinityPoint K) ((fixesInfinity_iff K g).mpr hz),
      fun x hx => hnone (slopePoint K x) ((hfinite x).mpr hx)⟩

/-- A matrix has a rational projective fixed point iff it has an eigenvalue in the base field. -/
private theorem exists_fixedPoint_iff_det (g : SL(2, K)) :
    (∃ P : ℙ K (Fin 2 → K), g • P = P) ↔
      ∃ a : K, (g.1 - a • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
  have hvec (a : K) (v : Fin 2 → K) :
      (g.1 - a • (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ v = 0 ↔ a • v = g • v := by
    change (g.1 - a • (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ v = 0 ↔ a • v = g.1 *ᵥ v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  constructor
  · rintro ⟨P, hP⟩
    rw [← Projectivization.mk_rep P, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff'] at hP
    obtain ⟨a, ha⟩ := hP
    exact ⟨a, Matrix.exists_mulVec_eq_zero_iff.mp ⟨P.rep, P.rep_nonzero, (hvec a _).mpr ha⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ha
    refine ⟨Projectivization.mk K v hv, ?_⟩
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨a, (hvec a v).mp hz⟩

/-- The slope tori account for precisely the fixed-point-free elements in Mathlib's PSL₂ action. -/
theorem exists_mem_slopeTorus_iff_fixedPointFree [Fintype K] [Finite E]
    (h : Module.finrank K E = 2) (g : PSL(2, K)) (hg : g ≠ 1) :
    (∃ x, g ∈ slopeTorus K E h x) ↔ ∀ P : ℙ K (Fin 2 → K), g • P ≠ P := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, K)) g
  change (∃ x, (g : PSL(2, K)) ∈ slopeTorus K E h x) ↔
    ∀ P : ℙ K (Fin 2 → K), (g : PSL(2, K)) • P ≠ P
  rw [exists_mem_slopeTorus_iff_no_rational_fixedPoint K E h g hg]
  simp only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, ← not_exists]
  rw [exists_fixedPoint_iff_det, exists_fixedPoint_iff_det]
  apply not_congr
  apply exists_congr
  intro a
  change (g.1.transpose - a • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 ↔ _
  rw [← Matrix.det_transpose (g.1 - a • 1)]
  simp

variable [Fintype K] [Fintype E]

/-- There are q² − q nonrational slopes. -/
theorem card_nonrationalSlope (h : Module.finrank K E = 2) :
    Nat.card (NonrationalSlope K E) = Fintype.card K * (Fintype.card K - 1) := by
  change (Set.range (algebraMap K E))ᶜ.ncard = _
  have hr : (Set.range (algebraMap K E)).ncard = Fintype.card K := by
    rw [Set.ncard_range_of_injective (algebraMap K E).injective, Nat.card_eq_fintype_card]
  rw [Set.ncard_compl (hs := Set.toFinite _) (hsc := Set.toFinite _), hr, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K) (V := E), h, pow_two, Nat.mul_sub_left_distrib, mul_one]

/-- Exactly two nonrational slopes label tori containing a given nonidentity torus element. -/
theorem card_slopes_of_mem (h : Module.finrank K E = 2) (g : PSL(2, K)) (hg : g ≠ 1)
    (hex : ∃ x : NonrationalSlope K E, g ∈ slopeTorus K E h x) :
    Nat.card {x : NonrationalSlope K E // g ∈ slopeTorus K E h x} = 2 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, K)) g
  obtain ⟨x, hx⟩ := hex
  have hfix := (mk_mem_slopeTorus_iff K E h x g).mp hx
  have hpair := fixesSlope_pair K E g hg x x.property hfix
  let y : NonrationalSlope K E := ⟨(x : E) ^ Fintype.card K, by
    rintro ⟨r, hr⟩
    exact x.property ⟨r, eq_of_eq_frobenius K E hr⟩⟩
  have hxy : x ≠ y := fun he => x.property ((pow_card_eq_self_iff K E x).mp
    (congrArg Subtype.val he).symm)
  have hyval : (y : E) = (x : E) ^ Fintype.card K := rfl
  have hs : {z : NonrationalSlope K E | (g : PSL(2, K)) ∈ slopeTorus K E h z} = {x, y} := by
    ext z
    change ((g : PSL(2, K)) ∈ slopeTorus K E h z) ↔ _
    rw [mk_mem_slopeTorus_iff]
    exact (Set.ext_iff.mp hpair (z : E)).trans (by
      simp only [← hyval, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.val_inj])
  exact (congrArg Set.ncard hs).trans (Set.ncard_pair hxy)

/-- A nonidentity root in a nonsplit torus, equivalently a root fixing a nonrational slope. -/
abbrev NonsplitRoots (h : Module.finrank K E = 2) (n : ℕ) :=
  {g : PSL(2, K) // g ^ n = 1 ∧ g ≠ 1 ∧ ∃ x, g ∈ slopeTorus K E h x}

/-- Removing the identity removes one root from each slope torus. -/
private theorem card_nonidentity_torus_roots (b : Module.Basis (Fin 2) K E) (n : ℕ) :
    Nat.card {g : torus K E b // g ^ n = 1 ∧ g ≠ 1} =
      n.gcd ((Nat.card K + 1) / (Nat.card K - 1).gcd 2) - 1 := by
  let S : Set (torus K E b) := {g | g ^ n = 1}
  have hs : (1 : torus K E b) ∈ S := one_pow n
  change (S \ {1}).ncard = _
  rw [Set.ncard_sdiff_singleton_of_mem hs]
  exact congrArg (· - 1) (card_torus_roots K E b n)

/-- A nonidentity root is counted at both conjugate slopes, giving the coefficient q(q−1)/2. -/
theorem card_nonsplitRoots (h : Module.finrank K E = 2) (n : ℕ) :
    Nat.card (NonsplitRoots K E h n) =
      Fintype.card K * (Fintype.card K - 1) / 2 *
        (n.gcd ((Nat.card K + 1) / (Nat.card K - 1).gcd 2) - 1) := by
  classical
  let X := NonrationalSlope K E
  let R := NonsplitRoots K E h n
  let T := slopeTorus K E h
  let m := n.gcd ((Nat.card K + 1) / (Nat.card K - 1).gcd 2) - 1
  let e : (Σ x : X, {g : T x // g ^ n = 1 ∧ g ≠ 1}) ≃
      (Σ g : R, {x : X // (g : PSL(2, K)) ∈ T x}) := {
    toFun := fun ⟨x, g⟩ =>
      ⟨⟨g.1.1, congrArg Subtype.val g.2.1, fun he => g.2.2 (Subtype.ext he), ⟨x, g.1.2⟩⟩,
        x, g.1.2⟩
    invFun := fun ⟨g, x⟩ =>
      ⟨x, ⟨g, x.2⟩, Subtype.ext g.2.1, fun he => g.2.2.1 (congrArg Subtype.val he)⟩
    left_inv := by rintro ⟨x, g⟩; rfl
    right_inv := by rintro ⟨g, x⟩; rfl }
  let : Fintype X := Fintype.ofFinite X
  let : Fintype R := Fintype.ofFinite R
  have htorus (x : X) : Nat.card {g : T x // g ^ n = 1 ∧ g ≠ 1} = m := by
    exact card_nonidentity_torus_roots K E _ n
  have hroot (g : R) : Nat.card {x : X // (g : PSL(2, K)) ∈ T x} = 2 :=
    card_slopes_of_mem K E h g g.2.2.1 g.2.2.2
  have hc := Nat.card_congr e
  simp only [Nat.card_sigma, htorus, hroot, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] at hc
  change Nat.card (NonrationalSlope K E) * m = Nat.card R * 2 at hc
  rw [card_nonrationalSlope K E h] at hc
  let q := Fintype.card K
  have hq : 0 < q := Fintype.card_pos
  have hd : 2 ∣ q * (q - 1) := by
    simpa [Nat.sub_add_cancel hq, mul_comm] using (Nat.even_mul_succ_self (q - 1)).two_dvd
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  calc
    Nat.card R * 2 = (q * (q - 1)) * m := hc.symm
    _ = (q * (q - 1) / 2 * 2) * m := by rw [Nat.div_mul_cancel hd]
    _ = (q * (q - 1) / 2 * m) * 2 := by rw [mul_right_comm]

/-- The nonsplit term counts all roots with no fixed point in the standard PSL₂ action. -/
theorem card_fixedPointFree_roots (h : Module.finrank K E = 2) (n : ℕ) :
    Nat.card {g : PSL(2, K) // g ^ n = 1 ∧ ∀ P : ℙ K (Fin 2 → K), g • P ≠ P} =
      Fintype.card K * (Fintype.card K - 1) / 2 *
        (n.gcd ((Nat.card K + 1) / (Nat.card K - 1).gcd 2) - 1) := by
  have hiff (g : PSL(2, K)) :
      (g ^ n = 1 ∧ ∀ P : ℙ K (Fin 2 → K), g • P ≠ P) ↔
        (g ^ n = 1 ∧ g ≠ 1 ∧ ∃ x, g ∈ slopeTorus K E h x) := by
    refine and_congr_right fun _ => ⟨fun hf => ?_, fun ⟨hg, ht⟩ => ?_⟩
    · have hg : g ≠ 1 := fun he => hf (infinityPoint K) (by simp [he])
      exact ⟨hg, (exists_mem_slopeTorus_iff_fixedPointFree K E h g hg).mpr hf⟩
    · exact (exists_mem_slopeTorus_iff_fixedPointFree K E h g hg).mp ht
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), card_nonsplitRoots K E h n]

end Counting

end FrobeniusPSL2.Nonsplit

#print axioms FrobeniusPSL2.Nonsplit.frobeniusLine_fixed_iff
#print axioms FrobeniusPSL2.Nonsplit.card_fixedPoints
#print axioms FrobeniusPSL2.Nonsplit.frobeniusLine_cycleType
#print axioms FrobeniusPSL2.Nonsplit.algebraMap_norm_eq_pow
#print axioms FrobeniusPSL2.Nonsplit.card_normOne
#print axioms FrobeniusPSL2.Nonsplit.normOneSL_injective
#print axioms FrobeniusPSL2.Nonsplit.center_le_range_normOneSL
#print axioms FrobeniusPSL2.Nonsplit.card_projective_kernel
#print axioms FrobeniusPSL2.Nonsplit.card_torus
#print axioms FrobeniusPSL2.Nonsplit.card_torus_roots
#print axioms FrobeniusPSL2.Nonsplit.exists_slopeBasis
#print axioms FrobeniusPSL2.Nonsplit.mk_mem_torus_iff_fixesSlope
#print axioms FrobeniusPSL2.Nonsplit.fixesSlope_pair
#print axioms FrobeniusPSL2.Nonsplit.card_nonrationalSlope
#print axioms FrobeniusPSL2.Nonsplit.card_slopes_of_mem
#print axioms FrobeniusPSL2.Nonsplit.exists_mem_slopeTorus_iff
#print axioms FrobeniusPSL2.Nonsplit.exists_mem_slopeTorus_iff_no_rational_fixedPoint
#print axioms FrobeniusPSL2.Nonsplit.exists_mem_slopeTorus_iff_fixedPointFree
#print axioms FrobeniusPSL2.Nonsplit.card_nonsplitRoots
#print axioms FrobeniusPSL2.Nonsplit.card_fixedPointFree_roots
