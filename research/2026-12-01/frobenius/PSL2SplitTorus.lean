import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases

/-!
The split tori of PSL₂ are the pointwise stabilisers of pairs of projective lines.
Reduce to the two coordinate axes by double transitivity. The diagonal lift has
entries u and u⁻¹, and its class is the identity exactly when u² = 1.

AI agents by Baris Ari
-/

open scoped Matrix MatrixGroups LinearAlgebra.Projectivization Pointwise
open Matrix Projectivization

namespace FrobeniusPSL2.Split

variable (F : Type*) [Field F]

/-- The projective line used by Mathlib's rank-two matrix group action. -/
abbrev Line := ℙ F (Fin 2 → F)

/-- An unordered pair of distinct lines. -/
abbrev LinePair := {s : Finset (Line F) // s.card = 2}

/-- A finite field of size q has q + 1 projective lines. -/
theorem card_line [Finite F] : Nat.card (Line F) = Nat.card F + 1 :=
  card_of_finrank_two F _ (by simp)

/-- There are q(q + 1)/2 unordered pairs of distinct projective lines. -/
theorem card_linePair [Finite F] :
    Nat.card (LinePair F) = Nat.card F * (Nat.card F + 1) / 2 := by
  classical
  let : Fintype (Line F) := Fintype.ofFinite _
  let e : LinePair F ≃ ↥(Finset.univ.powersetCard 2 : Finset (Finset (Line F))) :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_powersetCard_univ.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, ← Nat.card_eq_fintype_card, card_line, Nat.choose_two_right, mul_comm]
  simp

/-- The pointwise stabiliser of a pair in the actual projective special linear group. -/
def torus (s : LinePair F) : Subgroup PSL(2, F) :=
  fixingSubgroup PSL(2, F) (↑s.1 : Set (Line F))

/-- The projective point represented by the i-th coordinate vector. -/
private def axis (i : Fin 2) : Line F :=
  mk F (Pi.single i 1) (by simp)

/-- The coordinate axes are distinct. -/
private theorem axis_ne : axis F 0 ≠ axis F 1 := by
  intro h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
  simpa using congrFun ha 0

/-- The pair of coordinate axes. -/
noncomputable def axes : LinePair F := by
  classical
  exact ⟨{axis F 0, axis F 1}, Finset.card_eq_two.mpr ⟨_, _, axis_ne F, rfl⟩⟩

/-- The entries of a determinant-one diagonal matrix. -/
private def entries (u : Fˣ) (i : Fin 2) : F := if i = 0 then ↑u else ↑u⁻¹

/-- The determinant-one diagonal representation of the units. -/
def diagonalSL : Fˣ →* SL(2, F) where
  toFun u := ⟨Matrix.diagonal (entries F u), by simp [entries, Fin.prod_univ_two]⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.diagonal (entries F 1) = 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    simp [entries]
  map_mul' u v := by
    apply Subtype.ext
    change Matrix.diagonal (entries F (u * v)) =
      Matrix.diagonal (entries F u) * Matrix.diagonal (entries F v)
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [entries, mul_comm]

/-- The image of the diagonal representation in PSL₂. -/
def diagonalPSL : Fˣ →* PSL(2, F) :=
  (QuotientGroup.mk' _).comp (diagonalSL F)

/-- A diagonal lift acts on a vector by multiplying its coordinates. -/
private theorem diagonal_smul_apply (u : Fˣ) (v : Fin 2 → F) (i : Fin 2) :
    ((diagonalSL F u) • v) i = entries F u i * v i := by
  change (Matrix.diagonal (entries F u) *ᵥ v) i = _
  simp [Matrix.mulVec_diagonal]

/-- Fixing a projective point is the eigenvector equation for a representative. -/
private theorem sl_fixes_mk_iff (g : SL(2, F)) (v : Fin 2 → F) (hv : v ≠ 0) :
    g • mk F v hv = mk F v hv ↔ ∃ a : F, a • v = g • v := by
  rw [Projectivization.smul_mk, mk_eq_mk_iff']

/-- The kernel in PSL₂ consists of the scalar diagonal matrices, or u² = 1. -/
theorem diagonalPSL_eq_one_iff (u : Fˣ) : diagonalPSL F u = 1 ↔ u ^ 2 = 1 := by
  change ((diagonalSL F u : SL(2, F)) : PSL(2, F)) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  simp only [Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, heq⟩
    have h₀ : r = (u : F) := by
      change Matrix.scalar _ r = Matrix.diagonal (entries F u) at heq
      simpa [entries, Matrix.scalar_apply] using
        congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 0 0) heq
    exact Units.ext (by simpa [← h₀] using hr)
  · intro hu
    have hr : (u : F) ^ 2 = 1 := by simpa using congrArg Units.val hu
    have hinv : u⁻¹ = u := by
      exact (eq_inv_of_mul_eq_one_right (by simpa [pow_two] using hu)).symm
    refine ⟨u, hr, ?_⟩
    change Matrix.scalar _ (u : F) = Matrix.diagonal (entries F u)
    simp [Matrix.scalar_apply, entries, hinv]

/-- In characteristic two the only scalar parameter is 1, otherwise they are ±1. -/
theorem diagonalPSL_eq_one_iff_scalar (u : Fˣ) :
    diagonalPSL F u = 1 ↔ (u : F) = 1 ∨ (u : F) = -1 := by
  rw [diagonalPSL_eq_one_iff, ← Units.val_inj]
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
    (sq_eq_one_iff (a := (u : F)))

/-- The kernel has one parameter in characteristic two. -/
theorem diagonalPSL_eq_one_iff_charTwo (h : ringChar F = 2) (u : Fˣ) :
    diagonalPSL F u = 1 ↔ u = 1 := by
  rw [diagonalPSL_eq_one_iff_scalar, (neg_one_eq_one_iff.mpr h : (-1 : F) = 1), or_self]
  exact Units.val_inj (a := u) (b := (1 : Fˣ))

/-- Acting on a coordinate vector picks out the corresponding matrix column. -/
private theorem sl_smul_single (g : SL(2, F)) (i j : Fin 2) :
    (g • (Pi.single j 1 : Fin 2 → F)) i = g.1 i j := by
  change (g.1 *ᵥ Pi.single j 1) i = _
  simp

/-- A lift fixing both axes is diagonal with inverse entries. -/
private theorem sl_eq_diagonal (g : SL(2, F))
    (h : ∀ i, g • axis F i = axis F i) : ∃ u, diagonalSL F u = g := by
  have off (i j : Fin 2) (hne : i ≠ j) : g.1 i j = 0 := by
    obtain ⟨a, ha⟩ := (sl_fixes_mk_iff F g _ _).mp (h j)
    simpa [hne, sl_smul_single] using (congrFun ha i).symm
  have hd := g.2
  rw [Matrix.det_fin_two, off 0 1 (by decide), zero_mul, sub_zero] at hd
  have hinv : (g.1 0 0)⁻¹ = g.1 1 1 := (eq_inv_of_mul_eq_one_right hd).symm
  let u := Units.mkOfMulEqOne (g.1 0 0) (g.1 1 1) hd
  use u
  apply Subtype.ext
  change Matrix.diagonal (entries F u) = g.1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [entries, u, off, hinv]

/-- The standard diagonal elements fix both axes. -/
private theorem diagonal_fixes_axis (u : Fˣ) (j : Fin 2) :
    diagonalPSL F u • axis F j = axis F j := by
  change (diagonalSL F u : SL(2, F)) • axis F j = _
  apply (sl_fixes_mk_iff F _ _ _).mpr
  use entries F u j
  ext i
  by_cases h : j = i
  · subst i
    simp [diagonal_smul_apply]
  · simp [diagonal_smul_apply, Pi.single_eq_of_ne (Ne.symm h)]

/-- The image of the determinant-one diagonal subgroup is the standard split torus. -/
theorem diagonal_range : (diagonalPSL F).range = torus F (axes F) := by
  classical
  ext g
  constructor
  · rintro ⟨u, rfl⟩
    simpa [torus, axes, mem_fixingSubgroup_iff] using
      (And.intro (diagonal_fixes_axis F u 0) (diagonal_fixes_axis F u 1))
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    intro hg
    have hfix (i : Fin 2) : g • axis F i = axis F i := by
      change (g : PSL(2, F)) • axis F i = axis F i
      apply (mem_fixingSubgroup_iff _).mp hg
      fin_cases i <;> simp [axes]
    obtain ⟨u, rfl⟩ := sl_eq_diagonal F g hfix
    exact ⟨u, rfl⟩

/-- Every pair of distinct lines is a translate of the coordinate axes. -/
private theorem exists_smul_axes (s : LinePair F) :
    ∃ g : PSL(2, F), g • (↑(axes F).1 : Set (Line F)) = ↑s.1 := by
  classical
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.2
  obtain ⟨g, hx, hy⟩ := (MulAction.is_two_pretransitive_iff (G := SL(2, F))
    (α := Line F)).mp inferInstance (axis_ne F) hxy
  refine ⟨(g : PSL(2, F)), ?_⟩
  simp [axes, hs, Set.smul_set_insert, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, hx, hy]

/-- Every pair stabiliser is the image of the diagonal subgroup up to conjugacy. -/
noncomputable def torusEquivDiagonal (s : LinePair F) :
    (diagonalPSL F).range ≃* torus F s :=
  (MulEquiv.subgroupCongr (diagonal_range F)).trans
    (SubMulAction.fixingSubgroupEquivFixingSubgroup (exists_smul_axes F s).choose_spec)

/-- Each pair stabiliser is the multiplicative group modulo its square roots of one. -/
noncomputable def torusEquivUnits (s : LinePair F) :
    (Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).ker) ≃* torus F s := by
  have hk : (diagonalPSL F).ker = (powMonoidHom 2 : Fˣ →* Fˣ).ker := by
    ext u
    exact diagonalPSL_eq_one_iff F u
  exact (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    ((QuotientGroup.quotientKerEquivRange (diagonalPSL F)).trans (torusEquivDiagonal F s))

/-- A projective point with a zero coordinate is the other coordinate axis. -/
private theorem mk_eq_axis (v : Fin 2 → F) (hv : v ≠ 0) (i j : Fin 2)
    (hij : i ≠ j) (hi : v i = 0) : mk F v hv = axis F j := by
  apply (mk_eq_mk_iff' F _ _ _ _).mpr
  use v j
  ext k
  have hk : k = i ∨ k = j := by omega
  rcases hk with rfl | rfl
  · simp [hi, Pi.single_eq_of_ne hij]
  · simp

/-- A nonidentity diagonal class has exactly its coordinate axes as fixed points. -/
private theorem fixedBy_diagonal (u : Fˣ) (hu : diagonalPSL F u ≠ 1) :
    MulAction.fixedBy (Line F) (diagonalPSL F u) = ↑(axes F).1 := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hfix : (diagonalSL F u) • x = x := hx
    obtain ⟨a, ha⟩ := (sl_fixes_mk_iff F _ x.rep x.rep_nonzero).mp (by simpa using hfix)
    have hcoord (i : Fin 2) (hi : x.rep i ≠ 0) : a = entries F u i := by
      apply mul_right_cancel₀ hi
      simpa [diagonal_smul_apply] using congrFun ha i
    by_cases h₀ : x.rep 0 = 0
    · rw [← x.mk_rep, mk_eq_axis F _ _ 0 1 (by decide) h₀]
      simp [axes]
    by_cases h₁ : x.rep 1 = 0
    · rw [← x.mk_rep, mk_eq_axis F _ _ 1 0 (by decide) h₁]
      simp [axes]
    exfalso
    apply hu (diagonalPSL_eq_one_iff F u |>.mpr ?_)
    have h : u = u⁻¹ := Units.ext (by simpa [entries] using (hcoord 0 h₀).symm.trans (hcoord 1 h₁))
    rw [pow_two]
    exact (congrArg (· * u) h).trans (inv_mul_cancel u)
  · apply (mem_fixingSubgroup_iff_subset_fixedBy _).mp
    change diagonalPSL F u ∈ torus F (axes F)
    rw [← diagonal_range F]
    exact ⟨u, rfl⟩

/-- A nonidentity element in a pair stabiliser fixes precisely that pair of eigenlines. -/
theorem fixedBy_eq_of_mem_torus {s : LinePair F} {g : PSL(2, F)}
    (hg : g ∈ torus F s) (hne : g ≠ 1) : MulAction.fixedBy (Line F) g = ↑s.1 := by
  obtain ⟨k, hk⟩ := exists_smul_axes F s
  have hk' : k⁻¹ • (↑s.1 : Set (Line F)) = ↑(axes F).1 := by
    exact inv_smul_eq_iff.mpr hk.symm
  have ht : MulAut.conj k⁻¹ g ∈ torus F (axes F) := Set.conj_mem_fixingSubgroup hk' hg
  rw [← diagonal_range F] at ht
  obtain ⟨u, hu⟩ := ht
  have hune : diagonalPSL F u ≠ 1 := by
    rw [hu, ← map_one (MulAut.conj k⁻¹)]
    exact (MulAut.conj k⁻¹).injective.ne hne
  rw [← hk, ← fixedBy_diagonal F u hune, hu]
  simpa [MulAut.conj_apply, mul_assoc] using
    (MulAction.smul_fixedBy (Line F) (MulAut.conj k⁻¹ g) k).symm

/-- A nonidentity split element belongs to exactly one pair stabiliser. -/
theorem unique_torus_of_mem {s : LinePair F} {g : PSL(2, F)}
    (hg : g ∈ torus F s) (hne : g ≠ 1) : ∃! t, g ∈ torus F t := by
  refine ⟨s, hg, fun t ht => Subtype.ext (Finset.coe_injective ?_)⟩
  rw [← fixedBy_eq_of_mem_torus F ht hne, fixedBy_eq_of_mem_torus F hg hne]

/-- Belonging to a split torus is equivalent to being conjugate to a diagonal class. -/
theorem exists_mem_torus_iff_conj_diagonal (g : PSL(2, F)) :
    (∃ s, g ∈ torus F s) ↔ ∃ (k : PSL(2, F)) (u : Fˣ), MulAut.conj k (diagonalPSL F u) = g := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := exists_smul_axes F s
    have hr := SubMulAction.fixingSubgroup_map_conj_eq hk
    change (torus F (axes F)).map (MulAut.conj k).toMonoidHom = torus F s at hr
    rw [← hr, ← diagonal_range F, ← MonoidHom.range_comp] at hs
    obtain ⟨u, hu⟩ := hs
    exact ⟨k, u, hu⟩
  · rintro ⟨k, u, rfl⟩
    classical
    let t := (axes F).1.map (MulAction.toPerm k).toEmbedding
    have ht : (↑t : Set (Line F)) = k • (↑(axes F).1 : Set (Line F)) := by
      rw [Finset.coe_map]
      rfl
    refine ⟨⟨t, (Finset.card_map _).trans (axes F).2⟩, ?_⟩
    apply Set.conj_mem_fixingSubgroup ht.symm
    change diagonalPSL F u ∈ torus F (axes F)
    rw [← diagonal_range F]
    exact ⟨u, rfl⟩

/-- The split count can be recognised by two projective fixed points. -/
theorem exists_mem_torus_iff_ncard_fixedBy {g : PSL(2, F)} (hne : g ≠ 1) :
    (∃ s, g ∈ torus F s) ↔ (MulAction.fixedBy (Line F) g).ncard = 2 := by
  constructor
  · rintro ⟨s, hs⟩
    rw [fixedBy_eq_of_mem_torus F hs hne, Set.ncard_coe_finset, s.2]
  · classical
    intro h
    obtain ⟨x, y, hxy, hfix⟩ := Set.ncard_eq_two.mp h
    let s : LinePair F := ⟨{x, y}, Finset.card_eq_two.mpr ⟨x, y, hxy, rfl⟩⟩
    refine ⟨s, (mem_fixingSubgroup_iff_subset_fixedBy _).mpr ?_⟩
    simp [s, hfix]

/-- A split torus is isomorphic to the square subgroup of the units. -/
private noncomputable def torusEquivSquares (s : LinePair F) :
    torus F s ≃* (powMonoidHom 2 : Fˣ →* Fˣ).range :=
  (torusEquivUnits F s).symm.trans (QuotientGroup.quotientKerEquivRange _)

/-- Each split torus is cyclic of order (q − 1)/gcd(q − 1, 2). -/
theorem cyclic_and_card_torus [Finite F] (s : LinePair F) :
    IsCyclic (torus F s) ∧
      Nat.card (torus F s) = (Nat.card F - 1) / (Nat.card F - 1).gcd 2 := by
  refine ⟨(torusEquivSquares F s).isCyclic.mpr inferInstance, ?_⟩
  rw [Nat.card_congr (torusEquivSquares F s).toEquiv, IsCyclic.card_powMonoidHom_range,
    Nat.card_units]

/-- Over fields of size at least four, distinct pairs give distinct split tori. -/
theorem torus_injective [Finite F] (hq : 4 ≤ Nat.card F) : Function.Injective (torus F) := by
  intro s t hst
  let d := (Nat.card F - 1).gcd 2
  have hd : d ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  have hsize : d * Nat.card (torus F s) = Nat.card F - 1 := by
    rw [(cyclic_and_card_torus F s).2]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hs : 1 < Nat.card (torus F s) := by
    by_contra! h
    have hle := Nat.mul_le_mul_left d h
    rw [hsize, mul_one] at hle
    omega
  have : Nontrivial (torus F s) := Finite.one_lt_card_iff_nontrivial.mp hs
  obtain ⟨g, hg⟩ := exists_ne (1 : torus F s)
  have hne : (g : PSL(2, F)) ≠ 1 := fun h => hg (Subtype.ext h)
  exact (unique_torus_of_mem F g.2 hne).unique g.2 (hst ▸ g.2)

/-- For q ≥ 4 there are q(q + 1)/2 distinct split tori. -/
theorem card_tori [Finite F] (hq : 4 ≤ Nat.card F) :
    Nat.card (Set.range (torus F)) = Nat.card F * (Nat.card F + 1) / 2 :=
  (Nat.card_congr (Equiv.ofInjective _ (torus_injective F hq))).symm.trans (card_linePair F)

/-- The nonidentity n-th roots of unity in the torus of a given line pair. -/
abbrev TorusRoots (s : LinePair F) (n : ℕ) :=
  {g : torus F s // g ≠ 1 ∧ g ^ n = 1}

/-- Each split torus contributes gcd(n, its order) − 1 nonidentity roots. -/
theorem card_torusRoots [Finite F] (s : LinePair F) (n : ℕ) :
    Nat.card (TorusRoots F s n) =
      n.gcd ((Nat.card F - 1) / (Nat.card F - 1).gcd 2) - 1 := by
  let T := torus F s
  have : IsCyclic T := (cyclic_and_card_torus F s).1
  let : CommGroup T := IsCyclic.commGroup
  let K := (powMonoidHom n : T →* T).ker
  have h : {g : T | g ≠ 1 ∧ g ^ n = 1} = (K : Set T) \ {1} := by
    ext g
    simp [K, and_comm]
  change {g : T | g ≠ 1 ∧ g ^ n = 1}.ncard = _
  rw [h, Set.ncard_sdiff_singleton_of_mem (K.one_mem : (1 : T) ∈ (K : Set T))]
  change Nat.card K - 1 = _
  rw [IsCyclic.card_powMonoidHom_ker, (cyclic_and_card_torus F s).2, Nat.gcd_comm]

/-- Nonidentity projective elements split with two fixed lines and killed by the n-th power. -/
def splitRoots (n : ℕ) : Set PSL(2, F) :=
  {g | g ≠ 1 ∧ g ^ n = 1 ∧ ∃ s : LinePair F, g ∈ torus F s}

/-- Split roots are the disjoint union of the nonidentity roots over all line pairs. -/
private noncomputable def splitRootsEquiv (n : ℕ) :
    (Σ s : LinePair F, TorusRoots F s n) ≃ splitRoots F n := by
  let f : (Σ s : LinePair F, TorusRoots F s n) → splitRoots F n := fun ⟨s, g⟩ ↦
    ⟨g.1.1, fun h => g.2.1 (Subtype.ext h), congrArg Subtype.val g.2.2, ⟨s, g.1.2⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨s, g⟩ ⟨t, h⟩ hfg
    have he : g.1.1 = h.1.1 := congrArg Subtype.val hfg
    have hg : g.1.1 ≠ 1 := fun hh => g.2.1 (Subtype.ext hh)
    have ht : g.1.1 ∈ torus F t := he.symm ▸ h.1.2
    have hs : t = s := (unique_torus_of_mem F g.1.2 hg).unique ht g.1.2
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext (Subtype.ext he))
  · rintro ⟨g, hne, hpow, s, hs⟩
    refine ⟨⟨s, ⟨⟨g, hs⟩, ?_, ?_⟩⟩, rfl⟩
    · exact fun h => hne (congrArg Subtype.val h)
    · exact Subtype.ext hpow

/-- The complete split term of the PSL₂ root-count formula, with no lower bound on q. -/
theorem card_splitRoots [Finite F] (n : ℕ) :
    (splitRoots F n).ncard = Nat.card F * (Nat.card F + 1) / 2 *
      (n.gcd ((Nat.card F - 1) / (Nat.card F - 1).gcd 2) - 1) := by
  classical
  let : Fintype (Line F) := Fintype.ofFinite _
  let : Fintype (LinePair F) := inferInstance
  change Nat.card (splitRoots F n) = _
  rw [← Nat.card_congr (splitRootsEquiv F n), Nat.card_sigma]
  simp_rw [card_torusRoots, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, card_linePair]

end FrobeniusPSL2.Split

#print axioms FrobeniusPSL2.Split.card_line
#print axioms FrobeniusPSL2.Split.card_linePair
#print axioms FrobeniusPSL2.Split.torus
#print axioms FrobeniusPSL2.Split.axes
#print axioms FrobeniusPSL2.Split.diagonalSL
#print axioms FrobeniusPSL2.Split.diagonalPSL
#print axioms FrobeniusPSL2.Split.diagonal_range
#print axioms FrobeniusPSL2.Split.diagonalPSL_eq_one_iff
#print axioms FrobeniusPSL2.Split.diagonalPSL_eq_one_iff_scalar
#print axioms FrobeniusPSL2.Split.diagonalPSL_eq_one_iff_charTwo
#print axioms FrobeniusPSL2.Split.torusEquivDiagonal
#print axioms FrobeniusPSL2.Split.torusEquivUnits
#print axioms FrobeniusPSL2.Split.fixedBy_eq_of_mem_torus
#print axioms FrobeniusPSL2.Split.unique_torus_of_mem
#print axioms FrobeniusPSL2.Split.exists_mem_torus_iff_conj_diagonal
#print axioms FrobeniusPSL2.Split.exists_mem_torus_iff_ncard_fixedBy
#print axioms FrobeniusPSL2.Split.cyclic_and_card_torus
#print axioms FrobeniusPSL2.Split.torus_injective
#print axioms FrobeniusPSL2.Split.card_tori
#print axioms FrobeniusPSL2.Split.card_torusRoots
#print axioms FrobeniusPSL2.Split.splitRoots
#print axioms FrobeniusPSL2.Split.card_splitRoots
