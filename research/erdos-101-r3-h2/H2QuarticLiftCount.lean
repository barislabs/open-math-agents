import H2LatticeLine
import H2PairBound
import H2QuarticDirectionCount
import H2QuarticResidues

/-!
# Four-point lines on the canonical integer lifts of a modular quartic

Order the four points by their horizontal coordinate. Their endpoint displacement lies
in a bounded collection of directions, and a nonzero displacement has at most three
possible starting residues. Research by AI agents by Baris Ari.
-/

namespace H2QuarticLiftCount
open EuclideanGeometry H2LatticeLine
open scoped Classical

def Canonical (p : ℕ) (A : Point) : Prop :=
  0 ≤ A 0 ∧ A 0 < p ∧ 0 ≤ A 1 ∧ A 1 < p ∧ (A 1 : ZMod p) = (A 0 : ZMod p)^4

private theorem ordered_four (p : ℕ) (T : Finset ℝ²)
    (hT : ∀ P ∈ T, ∃ A, Canonical p A ∧ realPoint A = P)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∃ A B C D : Point, Canonical p A ∧ Canonical p B ∧ Canonical p C ∧ Canonical p D ∧
      realPoint A ∈ L ∧ realPoint B ∈ L ∧ realPoint C ∈ L ∧ realPoint D ∈ L ∧
      A 0 < B 0 ∧ B 0 < C 0 ∧ C 0 < D 0 := by
  classical
  let F := T.filter (fun P => P ∈ L)
  let lift (P : F) : Point := (hT P (Finset.mem_filter.mp P.property).1).choose
  have spec (P : F) : Canonical p (lift P) ∧ realPoint (lift P) = P :=
    (hT P (Finset.mem_filter.mp P.property).1).choose_spec
  let x (P : F) : ℤ := lift P 0
  have inj : Function.Injective x := by
    intro P Q eq
    obtain ⟨⟨_, _, py, pyp, pg⟩, hp⟩ := spec P
    obtain ⟨⟨_, _, qy, qyp, qg⟩, hq⟩ := spec Q
    have same := quartic_same_x p (lift P) (lift Q) py pyp qy qyp pg qg eq
    exact Subtype.ext (hp.symm.trans ((congrArg realPoint same).trans hq))
  let X := (Finset.univ : Finset F).image x
  have card : X.card = 4 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe]
    exact H2PairBound.four_points hL
  let e := X.orderEmbOfFin card
  have exists_preimage (i : Fin 4) : ∃ P : F, x P = e i := by
    obtain ⟨P, _, eq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem X card i)
    exact ⟨P, eq⟩
  choose P hP using exists_preimage
  have on (i : Fin 4) : realPoint (lift (P i)) ∈ L := by
    rw [(spec _).2]
    exact (Finset.mem_filter.mp (P i).property).2
  have ordered {i j : Fin 4} (lt : i < j) : lift (P i) 0 < lift (P j) 0 := by
    change x (P i) < x (P j)
    rw [hP, hP]
    exact e.strictMono lt
  exact ⟨lift (P 0), lift (P 1), lift (P 2), lift (P 3),
    (spec _).1, (spec _).1, (spec _).1, (spec _).1, on 0, on 1, on 2, on 3,
    ordered (by decide), ordered (by decide), ordered (by decide)⟩

abbrev Record (p : ℕ) := ZMod p × (ℤ × ℤ)

def endpointRecord (p : ℕ) (A D : Point) : Record p :=
  ((A 0 : ZMod p), (D 0 - A 0, D 1 - A 1))

private theorem record_injective (p : ℕ) {A D A' D' : Point}
    (cA : Canonical p A) (cD : Canonical p D) (cA' : Canonical p A')
    (cD' : Canonical p D') (eq : endpointRecord p A D = endpointRecord p A' D') :
    A = A' ∧ D = D' := by
  have ax := residue_injective p _ _ cA.1 cA.2.1 cA'.1 cA'.2.1 (congrArg Prod.fst eq)
  have dx : D 0 - A 0 = D' 0 - A' 0 := congrArg (fun r : Record p => r.2.1) eq
  exact ⟨quartic_same_x p A A' cA.2.2.1 cA.2.2.2.1 cA'.2.2.1 cA'.2.2.2.1
      cA.2.2.2.2 cA'.2.2.2.2 ax,
    quartic_same_x p D D' cD.2.2.1 cD.2.2.2.1 cD'.2.2.1 cD'.2.2.2.1
      cD.2.2.2.2 cD'.2.2.2.2 (by omega)⟩

private theorem displacement_cover (p : ℕ) {A D : Point} (cA : Canonical p A)
    (cD : Canonical p D) {m u v : ℤ} (mp : 0 < m) (up : 0 < u)
    (x : D 0 = A 0 + m*u) (y : D 1 = A 1 + m*v) (span : (p : ℤ) ≤ 4*m^2) :
    (endpointRecord p A D).2 ∈ H2QuarticDirectionCount.cover p (Nat.sqrt (4*p)) := by
  let q : ℤ := max u |v|
  have uq : u ≤ q := le_max_left ..
  have vq : |v| ≤ q := le_max_right ..
  have qp : 0 < q := up.trans_le uq
  obtain ⟨ax, _, ay, ayp, _⟩ := cA
  obtain ⟨_, dxp, dy0, dyp, _⟩ := cD
  have dx : m*u < p := by omega
  have dy : |m*v| < p := by rw [abs_lt]; constructor <;> omega
  rw [abs_mul, abs_of_pos mp] at dy
  have scale : m*q < p := by
    rcases le_total u |v| with h | h
    · simpa [q, max_eq_right h] using dy
    · simpa [q, max_eq_left h] using dx
  have qsq : q^2 ≤ 4*(p : ℤ) := by
    have pp : (0 : ℤ) < p := (mul_pos mp qp).trans scale
    have h₁ := mul_le_mul_of_nonneg_right span (sq_nonneg q)
    have h₂ : (m*q)^2 ≤ (p : ℤ)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr scale.le) (show 0 ≤ (p : ℤ) + m*q by positivity)]
    apply le_of_mul_le_mul_left _ pp
    calc (p : ℤ)*q^2 ≤ (4*m^2)*q^2 := h₁
      _ = 4*(m*q)^2 := by ring
      _ ≤ 4*(p : ℤ)^2 := by omega
      _ = (p : ℤ)*(4*(p : ℤ)) := by ring
  have edge : u = q ∨ v = q ∨ v = -q := by
    rcases le_total |v| u with h | h
    · exact Or.inl (max_eq_left h).symm
    · rw [show q = |v| from max_eq_right h]
      rcases le_total 0 v with hv | hv
      · right; left; exact (abs_of_nonneg hv).symm
      · right; right; rw [abs_of_nonpos hv, neg_neg]
  have qu : (q.toNat : ℤ) = q := Int.toNat_of_nonneg qp.le
  have uu : (u.toNat : ℤ) = u := Int.toNat_of_nonneg up.le
  have mu : (m.toNat : ℤ) = m := Int.toNat_of_nonneg mp.le
  have bound : q.toNat ≤ Nat.sqrt (4*p) := by
    apply Nat.le_sqrt.mpr
    have h : (q.toNat : ℤ)*(q.toNat : ℤ) ≤ 4*(p : ℤ) := by rw [qu]; nlinarith only [qsq]
    exact_mod_cast h
  have scaleNat : m.toNat*q.toNat ≤ p := by
    have h : (m.toNat : ℤ)*(q.toNat : ℤ) ≤ (p : ℤ) := by rw [mu, qu]; exact scale.le
    exact_mod_cast h
  have covered := H2QuarticDirectionCount.mem_cover p (Nat.sqrt (4*p)) q.toNat u.toNat
    m.toNat v (by omega) (by omega) (by rw [qu]; exact (abs_le.mp vq).1)
    (by rw [qu]; exact (abs_le.mp vq).2) (by omega) bound (by omega) scaleNat
  simpa [endpointRecord, uu, mu, x, y] using covered

private theorem record_properties (p : ℕ) [Fact p.Prime] {A B C D : Point}
    (cA : Canonical p A) (cB : Canonical p B) (cC : Canonical p C) (cD : Canonical p D)
    (ab : A 0 < B 0) (bc : B 0 < C 0) (cd : C 0 < D 0)
    (colB : Collinear ℝ ({realPoint A,realPoint D,realPoint B} : Set ℝ²))
    (colC : Collinear ℝ ({realPoint A,realPoint D,realPoint C} : Set ℝ²)) :
    let r := endpointRecord p A D
    r.2 ∈ H2QuarticDirectionCount.cover p (Nat.sqrt (4*p)) ∧
      (r.2.1 : ZMod p) ≠ 0 ∧ (r.1 + (r.2.1 : ZMod p))^4 - r.1^4 = (r.2.2 : ZMod p) := by
  obtain ⟨m, u, v, mp, up, _, dx, dy, offsets⟩ := primitive_segment A D (by omega)
  obtain ⟨i, i0, im, bx, by'⟩ := offsets B colB ab.le (by omega)
  obtain ⟨j, j0, jm, cx, cy⟩ := offsets C colC (by omega) cd.le
  have un := modular_nonzero p u up (direction_small p A D m u mp up dx cA.1 cD.2.1)
  have nz (X Y : Point) (hX : Canonical p X) (hY : Canonical p Y) (h : X 0 < Y 0) :
      (X 0 : ZMod p) ≠ (Y 0 : ZMod p) :=
    fun eq => h.ne (residue_injective p _ _ hX.1 hX.2.1 hY.1 hY.2.1 eq)
  let t : ZMod p := A 0
  let a : ZMod p := (v : ZMod p) / (u : ZMod p)
  let b : ZMod p := (A 1 : ZMod p) - a*t
  have xa : (A 0 : ZMod p) = t + (u : ZMod p)*0 := by simp [t]
  have xb : (B 0 : ZMod p) = t + (u : ZMod p)*(i : ZMod p) := by rw [bx]; push_cast; ring
  have xc : (C 0 : ZMod p) = t + (u : ZMod p)*(j : ZMod p) := by rw [cx]; push_cast; ring
  have xd : (D 0 : ZMod p) = t + (u : ZMod p)*(m : ZMod p) := by rw [dx]; push_cast; ring
  have root (P : Point) (k : ℤ) (hP : Canonical p P) (hx : P 0 = A 0 + k*u)
      (hy : P 1 = A 1 + k*v) : (P 0 : ZMod p)^4 = a*(P 0 : ZMod p)+b :=
    modular_quartic p A P u v k un hx hy hP.2.2.2.2
  have ha := root A 0 cA (by simp) (by simp)
  have hb := root B i cB bx by'
  have hc := root C j cC cx cy
  have hd := root D m cD dx dy
  have div := H2QuarticResidues.quartic_progression_dvd p i j m t (u : ZMod p) a b un
    (by simpa only [← xa, ← xb] using nz A B cA cB ab)
    (by simpa only [← xa, ← xc] using nz A C cA cC (by omega))
    (by simpa only [← xa, ← xd] using nz A D cA cD (by omega))
    (by simpa only [← xb, ← xc] using nz B C cB cC bc)
    (by simpa only [← xb, ← xd] using nz B D cB cD (by omega))
    (by simpa only [← xc, ← xd] using nz C D cC cD cd)
    (by simpa only [← xa] using ha) (by simpa only [← xb] using hb)
    (by simpa only [← xc] using hc) (by simpa only [← xd] using hd)
  obtain ⟨pos, upper⟩ := H2QuarticResidues.integer_dispersion_bounds i j m i0 j0 im jm mp
  have dp : D 0 - A 0 < p := by have a0 := cA.1; have d0 := cD.2.1; omega
  refine ⟨displacement_cover p cA cD mp up dx dy ((Int.le_of_dvd pos div).trans upper),
    modular_nonzero p (D 0 - A 0) (by omega) dp, ?_⟩
  simp [endpointRecord, cA.2.2.2.2, cD.2.2.2.2]

/-- A finite real drawing in the canonical quartic graph has at most
`12*p*sqrt(4*p)` exact four-point lines. Each line is charged to its extreme pair. -/
theorem four_line_bound (p : ℕ) [Fact p.Prime] (large : 5 ≤ p) (T : Finset ℝ²)
    (hT : ∀ P ∈ T, ∃ A, Canonical p A ∧ realPoint A = P) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ 12*p*Nat.sqrt (4*p) := by
  classical
  let F := (H2PairBound.four_lines_finite T).toFinset
  have four : ∀ L : F, (L : AffineSubspace ℝ ℝ²) ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun L => (Set.Finite.mem_toFinset _).mp L.property
  choose A B C D facts using (fun L : F => ordered_four p T hT (four L))
  let r (L : F) := endpointRecord p (A L) (D L)
  have line_eq (L : F) : line[ℝ, realPoint (A L), realPoint (D L)] = L := by
    obtain ⟨_, _, _, _, aL, _, _, dL, ab, bc, cd⟩ := facts L
    refine H2PairBound.line_through (four L) aL dL ?_
    intro eq
    have ex : ((A L 0 : ℤ) : ℝ) = (D L 0 : ℤ) := by
      simpa [realPoint] using congrArg (fun P : ℝ² => P 0) eq
    have hx : A L 0 = D L 0 := by exact_mod_cast ex
    omega
  have inj : Function.Injective r := by
    intro L M eq
    obtain ⟨cA, _, _, cD, _⟩ := facts L
    obtain ⟨cA', _, _, cD', _⟩ := facts M
    obtain ⟨eqA, eqD⟩ := record_injective p cA cD cA' cD' eq
    apply Subtype.ext
    rw [← line_eq L, ← line_eq M, eqA, eqD]
  have properties (L : F) : (r L).2 ∈ H2QuarticDirectionCount.cover p (Nat.sqrt (4*p)) ∧
      ((r L).2.1 : ZMod p) ≠ 0 ∧
      ((r L).1 + ((r L).2.1 : ZMod p))^4 - (r L).1^4 = ((r L).2.2 : ZMod p) := by
    obtain ⟨cA, cB, cC, cD, aL, bL, cL, dL, ab, bc, cd⟩ := facts L
    have col (P : Point) (h : realPoint P ∈ (L : AffineSubspace ℝ ℝ²)) :
        Collinear ℝ ({realPoint (A L),realPoint (D L),realPoint P} : Set ℝ²) := by
      have on : realPoint P ∈ line[ℝ, realPoint (A L), realPoint (D L)] := line_eq L ▸ h
      apply (collinear_insert_of_mem_affineSpan_pair on).subset
      simp [Set.insert_subset_iff]
    exact record_properties p cA cB cC cD ab bc cd (col _ bL) (col _ cL)
  let S := (Finset.univ : Finset F).image r
  have card : S.card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe]
    exact (Set.ncard_eq_toFinset_card _ (H2PairBound.four_lines_finite T)).symm
  rw [← card]
  have prop (w : Record p) (hw : w ∈ S) :
      w.2 ∈ H2QuarticDirectionCount.cover p (Nat.sqrt (4*p)) ∧ (w.2.1 : ZMod p) ≠ 0 ∧
      (w.1 + (w.2.1 : ZMod p))^4 - w.1^4 = (w.2.2 : ZMod p) := by
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hw
    exact properties L
  exact H2QuarticDirectionCount.quartic_record_card p p (Nat.sqrt (4*p)) large S
    (fun w hw => (prop w hw).1) (fun w hw => (prop w hw).2.1) (fun w hw => (prop w hw).2.2)

/-- The H2 sparsity inequality for a full-size least-residue quartic drawing. -/
theorem full_size_sparse (p s : ℕ) [Fact p.Prime] (large : 5 ≤ p)
    (threshold : 576*s^2 < p) (T : Finset ℝ²) (card : T.card = p)
    (hT : ∀ P ∈ T, ∃ A, Canonical p A ∧ realPoint A = P) :
    s*(linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card^2 := by
  let q := Nat.sqrt (4*p)
  have qsq : q*q ≤ 4*p := by simpa [q, pow_two] using Nat.sqrt_le' (4*p)
  have small : 12*s*q < p := by
    by_contra! h
    have hp : 0 < p := by omega
    have h₁ := Nat.mul_le_mul h h
    have h₂ := Nat.mul_le_mul_left (144*s^2) qsq
    have h₃ := Nat.mul_lt_mul_of_pos_right threshold hp
    nlinarith only [h₁, h₂, h₃]
  have bound := Nat.mul_le_mul_left s (four_line_bound p large T hT)
  have strict := Nat.mul_lt_mul_of_pos_left small (show 0 < p by omega)
  rw [card]
  change s*(linesWithPointsFor 4 (T : Set ℝ²)).ncard < p^2
  calc
    _ ≤ s*(12*p*q) := bound
    _ = p*(12*s*q) := by ring
    _ < p^2 := by simpa [pow_two] using strict

#print axioms four_line_bound
#print axioms full_size_sparse

end H2QuarticLiftCount
