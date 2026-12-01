import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! Middle points on the two fans of a least-slope chord are distinct.
Each selected chord is recorded by its outer endpoints and one middle point.

AI agents by Baris Ari
-/

namespace H2ExtremeSlope

abbrev Point := ℝ × ℝ
abbrev Edge := Point × Point

noncomputable def slope (e : Edge) : ℝ := (e.2.2 - e.1.2) / (e.2.1 - e.1.1)

def hits (e : Edge) (b : Point) : Prop :=
  e.1.1 < b.1 ∧ b.1 < e.2.1 ∧
  b.2 - e.1.2 = (b.1 - e.1.1) * slope e ∧
  e.2.2 - b.2 = (e.2.1 - b.1) * slope e

/-- The slope of the crossed chord is the horizontal-distance-weighted
average of the two slopes through its common middle point. -/
theorem cross_slope {x y b : Point} {u v : ℝ}
    (hx : b.2 - x.2 = (b.1 - x.1) * u) (hy : y.2 - b.2 = (y.1 - b.1) * v) :
    slope (x, y) = ((b.1 - x.1) * u + (y.1 - b.1) * v) / (y.1 - x.1) := by
  unfold slope
  change (y.2 - x.2) / (y.1 - x.1) = _
  congr 1
  linarith only [hx, hy]

theorem lt_cross_slope {x y b : Point} {u v k : ℝ} (left : x.1 < b.1) (right : b.1 < y.1)
    (hx : b.2 - x.2 = (b.1 - x.1) * u) (hy : y.2 - b.2 = (y.1 - b.1) * v)
    (hu : k < u) (hv : k < v) : k < slope (x, y) := by
  rw [cross_slope hx hy, lt_div_iff₀ (sub_pos.mpr (left.trans right))]
  have hl := mul_lt_mul_of_pos_left hu (sub_pos.mpr left)
  have hr := mul_lt_mul_of_pos_left hv (sub_pos.mpr right)
  linarith only [hl, hr]

open scoped Classical BigOperators

noncomputable def row (E : Finset Edge) (x : Point) : Finset Edge := E.filter fun e => e.1 = x
noncomputable def col (E : Finset Edge) (y : Point) : Finset Edge := E.filter fun e => e.2 = y

/-- At any least-slope edge, one middle dot appears at most once in
the union of its row and column. -/
theorem least_edge_fans_injective (E : Finset Edge) (e : Edge) (he : e ∈ E)
    (least : ∀ f ∈ E, slope e ≤ slope f) (middle : Edge → Point)
    (valid : ∀ f ∈ E, hits f (middle f))
    (distinct : ∀ f ∈ E, ∀ g ∈ E, f ≠ g → (f.1 = g.1 ∨ f.2 = g.2) → slope f ≠ slope g) :
    Set.InjOn middle ((row E e.1 ∪ col E e.2 : Finset Edge) : Set Edge) := by
  classical
  let R := row E e.1
  let C := col E e.2
  have hrow : ∀ {p : Edge}, p ∈ R → p ∈ E ∧ p.1 = e.1 := fun h => Finset.mem_filter.mp h
  have hcol : ∀ {p : Edge}, p ∈ C → p ∈ E ∧ p.2 = e.2 := fun h => Finset.mem_filter.mp h
  have rowInj : Set.InjOn middle (R : Set Edge) := by
    intro p hp q hq equal
    obtain ⟨hp, pr⟩ := hrow (Finset.mem_coe.mp hp)
    obtain ⟨hq, qr⟩ := hrow (Finset.mem_coe.mp hq)
    by_contra ne
    have pq := pr.trans qr.symm
    obtain ⟨left, _, hp', _⟩ := valid p hp
    obtain ⟨_, _, hq', _⟩ := valid q hq
    rw [← equal, ← pq] at hq'
    have agree := mul_left_cancel₀ (sub_ne_zero.mpr left.ne') (hp'.symm.trans hq')
    exact distinct p hp q hq ne (.inl pq) agree
  have colInj : Set.InjOn middle (C : Set Edge) := by
    intro p hp q hq equal
    obtain ⟨hp, pc⟩ := hcol (Finset.mem_coe.mp hp)
    obtain ⟨hq, qc⟩ := hcol (Finset.mem_coe.mp hq)
    by_contra ne
    have pq := pc.trans qc.symm
    obtain ⟨_, right, _, hp'⟩ := valid p hp
    obtain ⟨_, _, _, hq'⟩ := valid q hq
    rw [← equal, ← pq] at hq'
    have agree := mul_left_cancel₀ (sub_ne_zero.mpr right.ne') (hp'.symm.trans hq')
    exact distinct p hp q hq ne (.inr pq) agree
  have er : e ∈ R := Finset.mem_filter.mpr ⟨he, rfl⟩
  have ec : e ∈ C := Finset.mem_filter.mpr ⟨he, rfl⟩
  have crossEq {p q : Edge} (hpR : p ∈ R) (hqC : q ∈ C) (equal : middle p = middle q) : p = q := by
    by_cases pe : p = e
    · subst p
      exact colInj ec hqC equal
    by_cases qe : q = e
    · subst q
      exact rowInj hpR er equal
    obtain ⟨hp, pr⟩ := hrow hpR
    obtain ⟨hq, qc⟩ := hcol hqC
    have pu : slope e < slope p := lt_of_le_of_ne (least p hp)
      (distinct e he p hp (fun h => pe h.symm) (.inl pr.symm))
    have qv : slope e < slope q := lt_of_le_of_ne (least q hq)
      (distinct e he q hq (fun h => qe h.symm) (.inr qc.symm))
    obtain ⟨left, _, hl, _⟩ := valid p hp
    obtain ⟨_, right, _, hr⟩ := valid q hq
    rw [pr] at left hl
    rw [qc, ← equal] at right hr
    have contradiction := lt_cross_slope left right hl hr pu qv
    exact (lt_irrefl _ (by simpa only [Prod.mk.eta] using contradiction)).elim
  intro p hp q hq equal
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hp | hp <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hq | hq
  · exact rowInj hp hq equal
  · exact crossEq hp hq equal
  · exact (crossEq hq hp equal.symm).symm
  · exact colInj hp hq equal

theorem row_inter_col (E : Finset Edge) {e : Edge} (he : e ∈ E) :
    row E e.1 ∩ col E e.2 = {e} := by
  ext f
  constructor
  · intro hf
    obtain ⟨hr, hc⟩ := Finset.mem_inter.mp hf
    exact Finset.mem_singleton.mpr
      (Prod.ext (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hc).2)
  · intro hf
    obtain rfl := Finset.mem_singleton.mp hf
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨he, rfl⟩, Finset.mem_filter.mpr ⟨he, rfl⟩⟩

theorem least_edge_middle_count (E : Finset Edge) (nonempty : E.Nonempty)
    (middle : Edge → Point) (palette : Finset Point)
    (valid : ∀ e ∈ E, middle e ∈ palette ∧ hits e (middle e))
    (distinct : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → slope e ≠ slope f) :
    ∃ e ∈ E, (∀ f ∈ E, slope e ≤ slope f) ∧
      (row E e.1).card + (col E e.2).card ≤ palette.card + 1 := by
  classical
  obtain ⟨e, he, least⟩ := Finset.exists_min_image E slope nonempty
  refine ⟨e, he, least, ?_⟩
  let fans := row E e.1 ∪ col E e.2
  have injective :=
    least_edge_fans_injective E e he least middle (fun f hf => (valid f hf).2) distinct
  have fansSub : fans ⊆ E :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have labels : fans.image middle ⊆ palette := by
    intro b hb
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
    exact (valid f (fansSub hf)).1
  have size : fans.card ≤ palette.card :=
    (Finset.card_image_of_injOn injective).symm.le.trans (Finset.card_le_card labels)
  have count := Finset.card_union_add_card_inter (row E e.1) (col E e.2)
  rw [row_inter_col E he, Finset.card_singleton] at count
  exact count.symm.le.trans (Nat.add_le_add_right size 1)

theorem complete_minimum_middle_count (X Y palette : Finset Point)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (middle : Edge → Point)
    (valid : ∀ e ∈ X ×ˢ Y, middle e ∈ palette ∧ hits e (middle e))
    (distinct : ∀ e ∈ X ×ˢ Y, ∀ f ∈ X ×ˢ Y, e ≠ f →
      (e.1 = f.1 ∨ e.2 = f.2) → slope e ≠ slope f) : X.card + Y.card - 1 ≤ palette.card := by
  classical
  obtain ⟨e, he, _, count⟩ :=
    least_edge_middle_count (X ×ˢ Y) (hX.product hY) middle palette valid distinct
  obtain ⟨x, y⟩ := e
  obtain ⟨hx, hy⟩ : x ∈ X ∧ y ∈ Y := Finset.mem_product.mp he
  have rows : row (X ×ˢ Y) x = {x} ×ˢ Y := by
    ext ⟨u, v⟩
    by_cases h : u = x
    · subst u; simp [row, hx]
    · simp [row, h, Ne.symm h]
  have cols : col (X ×ˢ Y) y = X ×ˢ {y} := by
    ext ⟨u, v⟩
    by_cases h : v = y
    · subst v; simp [col, hy]
    · simp [col, h, Ne.symm h]
  rw [rows, cols, Finset.card_product, Finset.card_product, Finset.card_singleton,
    Finset.card_singleton, one_mul, mul_one] at count
  omega

/-- The remaining edges after deleting `t` least-slope rows and columns.
All admissible choices of middle roles share the same remaining edges. -/
theorem least_slope_prefix (X Y : Finset Point) (E : Finset Edge) (sub : E ⊆ X ×ˢ Y)
    (distinct : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → slope e ≠ slope f)
    (t : ℕ) (hx : t ≤ X.card) (hy : t ≤ Y.card) :
    ∃ F ⊆ E, F.card ≤ (X.card-t)*(Y.card-t) ∧
      ∀ middle : Edge → Point, (∀ e ∈ E, hits e (middle e)) →
        ∀ b : Point, ((E \ F).filter fun e => middle e = b).card ≤ t := by
  classical
  induction t generalizing X Y E with
  | zero =>
    refine ⟨E, Finset.Subset.refl _, ?_, ?_⟩
    · simpa using (Finset.card_le_card sub).trans_eq (Finset.card_product X Y)
    · simp
  | succ t ih =>
    by_cases nonempty : E.Nonempty
    · obtain ⟨e, he, least⟩ := Finset.exists_min_image E slope nonempty
      let D := row E e.1 ∪ col E e.2
      let R := E \ D
      obtain ⟨ex, ey⟩ := Finset.mem_product.mp (sub he)
      have subR : R ⊆ (X.erase e.1) ×ˢ (Y.erase e.2) := by
        intro f hf
        obtain ⟨hf, hout⟩ := Finset.mem_sdiff.mp hf
        obtain ⟨hfX, hfY⟩ := Finset.mem_product.mp (sub hf)
        refine Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨?_, hfX⟩, Finset.mem_erase.mpr ⟨?_, hfY⟩⟩
        · exact fun eq => hout (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hf, eq⟩)))
        · exact fun eq => hout (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hf, eq⟩)))
      have rsub : R ⊆ E := Finset.sdiff_subset
      have xsize := Finset.card_erase_add_one ex
      have ysize := Finset.card_erase_add_one ey
      obtain ⟨F, fs, capacity, kept⟩ := ih (X.erase e.1) (Y.erase e.2) R subR
        (fun f hf g hg => distinct f (rsub hf) g (rsub hg)) (by omega) (by omega)
      have xe : (X.erase e.1).card - t = X.card - (t+1) := by omega
      have ye : (Y.erase e.2).card - t = Y.card - (t+1) := by omega
      rw [xe, ye] at capacity
      refine ⟨F, fs.trans rsub, capacity, ?_⟩
      intro middle valid b
      have inj := least_edge_fans_injective E e he least middle valid distinct
      have one : (D.filter fun f => middle f = b).card ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro p q hp hq
        obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
        obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hq
        exact inj hp hq (hp'.trans hq'.symm)
      have rest := kept middle (fun f hf => valid f (rsub hf)) b
      have covered : ((E \ F).filter fun f => middle f = b) ⊆
          (D.filter fun f => middle f = b) ∪ ((R \ F).filter fun f => middle f = b) := by
        intro f hf
        obtain ⟨⟨hf, hf'⟩, hb⟩ := (Finset.mem_filter.mp hf).imp Finset.mem_sdiff.mp id
        exact Finset.mem_union.mpr (if inside : f ∈ D then .inl (Finset.mem_filter.mpr ⟨inside, hb⟩)
          else .inr (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hf, inside⟩, hf'⟩, hb⟩))
      calc
        _ ≤ (D.filter fun f => middle f = b).card + ((R \ F).filter fun f => middle f = b).card :=
          (Finset.card_le_card covered).trans (Finset.card_union_le ..)
        _ ≤ t+1 := by omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
      subst E
      exact ⟨∅, by simp, by simp, by simp⟩

noncomputable def multiplicity (E : Finset Edge) (middle : Edge → Point) (b : Point) : ℕ :=
  (E.filter fun e => middle e = b).card

theorem count_middle_labels (E : Finset Edge) (middle : Edge → Point) (B : Finset Point) :
    (E.filter fun e => middle e ∈ B).card = ∑ b ∈ B, multiplicity E middle b := by
  classical
  let S := E.filter fun e => middle e ∈ B
  have map : Set.MapsTo middle (S : Set Edge) B :=
    fun _ h => (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise map]
  apply Finset.sum_congr rfl
  intro b hb
  unfold multiplicity
  congr 1
  ext e
  by_cases eq : middle e = b <;> simp [S, eq, hb]

/-- The total uses above `t` per middle label fit in the smaller rectangle. -/
theorem middle_multiplicity_tail (X Y B : Finset Point) (E : Finset Edge) (middle : Edge → Point)
    (sub : E ⊆ X ×ˢ Y) (valid : ∀ e ∈ E, hits e (middle e))
    (distinct : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → slope e ≠ slope f)
    (t : ℕ) (hx : t ≤ X.card) (hy : t ≤ Y.card) :
    (∑ b ∈ B, (multiplicity E middle b - t)) ≤ (X.card-t)*(Y.card-t) := by
  classical
  obtain ⟨F, fs, cap, cutoff⟩ := least_slope_prefix X Y E sub distinct t hx hy
  have survives (b : Point) : multiplicity E middle b - t ≤ multiplicity F middle b := by
    let A := E.filter fun e => middle e = b
    let D := F.filter fun e => middle e = b
    have part : (A \ D).card + D.card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ fs)
    have eq : A \ D = (E \ F).filter fun e => middle e = b := by
      ext e
      simp only [A, D, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have cut := cutoff middle valid b
    rw [← eq] at cut
    change A.card - t ≤ D.card
    omega
  calc
    _ ≤ ∑ b ∈ B, multiplicity F middle b := Finset.sum_le_sum (fun b _ => survives b)
    _ = (F.filter fun e => middle e ∈ B).card := (count_middle_labels F middle B).symm
    _ ≤ F.card := Finset.card_filter_le ..
    _ ≤ _ := cap

/-- A single deletion works for both middle roles, so the two selected
sets of middle labels have to share the capacity of the remaining table. -/
theorem two_middle_cover_bound (X Y B C : Finset Point) (E : Finset Edge)
    (middle other : Edge → Point)
    (sub : E ⊆ X ×ˢ Y) (valid : ∀ e ∈ E, hits e (middle e))
    (validOther : ∀ e ∈ E, hits e (other e))
    (distinct : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → slope e ≠ slope f)
    (t : ℕ) (hx : t ≤ X.card) (hy : t ≤ Y.card) :
    (E.filter fun e => middle e ∈ B ∨ other e ∈ C).card ≤
      t * (B.card + C.card) + (X.card - t) * (Y.card - t) := by
  classical
  obtain ⟨F, _, cap, cutoff⟩ := least_slope_prefix X Y E sub distinct t hx hy
  let R := E \ F
  have counted (f : Edge → Point) (S : Finset Point) (good : ∀ e ∈ E, hits e (f e)) :
      (R.filter fun e => f e ∈ S).card ≤ t*S.card := by
    rw [count_middle_labels]
    calc
      _ ≤ ∑ _ ∈ S, t := Finset.sum_le_sum (fun b _ => cutoff f good b)
      _ = _ := by simp [Nat.mul_comm]
  have covered : E.filter (fun e => middle e ∈ B ∨ other e ∈ C) ⊆
      F ∪ ((R.filter fun e => middle e ∈ B) ∪ (R.filter fun e => other e ∈ C)) := by
    intro e he
    obtain ⟨he, hb | hc⟩ := Finset.mem_filter.mp he
    · by_cases inside : e ∈ F
      · exact Finset.mem_union.mpr (.inl inside)
      · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, inside⟩, hb⟩))))
    · by_cases inside : e ∈ F
      · exact Finset.mem_union.mpr (.inl inside)
      · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, inside⟩, hc⟩))))
  refine (Finset.card_le_card covered).trans ((Finset.card_union_le ..).trans ?_)
  have all := (Finset.card_union_le ..).trans
    (Nat.add_le_add (counted middle B valid) (counted other C validOther))
  rw [Nat.mul_add]
  omega

/-- Delete one row and one column at a time through a least-slope entry.
At most `palette.card` present entries disappear at each step. -/
theorem middle_palette_edge_bound (X Y palette : Finset Point) (E : Finset Edge)
    (middle : Edge → Point)
    (sub : E ⊆ X ×ˢ Y)
    (valid : ∀ e ∈ E, middle e ∈ palette ∧ hits e (middle e))
    (distinct : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → slope e ≠ slope f)
    (t : ℕ) (hx : t ≤ X.card) (hy : t ≤ Y.card) :
    E.card + t*(X.card+Y.card) ≤ X.card*Y.card + t*(t+palette.card) := by
  classical
  have count := two_middle_cover_bound X Y palette ∅ E middle middle sub
    (fun e he => (valid e he).2) (fun e he => (valid e he).2) distinct t hx hy
  have whole : (E.filter fun e => middle e ∈ palette ∨ middle e ∈ (∅ : Finset Point)) = E :=
    Finset.filter_true_of_mem fun e he => Or.inl (valid e he).1
  rw [whole, Finset.card_empty, add_zero] at count
  let u := X.card-t
  let v := Y.card-t
  have xsize : X.card = u+t := (Nat.sub_add_cancel hx).symm
  have ysize : Y.card = v+t := (Nat.sub_add_cancel hy).symm
  change E.card ≤ t*palette.card+u*v at count
  rw [xsize, ysize]
  nlinarith only [count]

/-- Optimising over the sizes of the four ordered roles. The second bound
is the hole count using the smallest role as middle and the next two as outer. -/
theorem four_role_constant {a b c d n M : ℝ} (ha : 0 ≤ a)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (total : n = a+b+c+d)
    (pairs : M ≤ a*b)
    (holes : c ≤ a+b → M ≤ b*c-(b+c-a)^2/4+1/4) :
    M ≤ 3*n^2/64+1/4 := by
  by_cases regular : c ≤ a+b
  · have scale : 3*(b+c) ≤ 2*(n-a) := by linarith
    have weighted := mul_le_mul_of_nonneg_left scale ha
    have aBound : 4*a ≤ n := by linarith
    have product := mul_nonneg (show 0 ≤ n-4*a by linarith) (show 0 ≤ 9*n-28*a by linarith)
    nlinarith only [holes regular, weighted, product, sq_nonneg (b-c)]
  · have smaller : 3*(a+b) ≤ n := by linarith [lt_of_not_ge regular]
    have nonneg : 0 ≤ 3*(a+b) := by linarith
    have squared := mul_le_mul smaller smaller nonneg (nonneg.trans smaller)
    nlinarith only [pairs, squared, sq_nonneg (a-b), sq_nonneg n]

#print axioms cross_slope
#print axioms least_edge_fans_injective
#print axioms least_edge_middle_count
#print axioms complete_minimum_middle_count
#print axioms least_slope_prefix
#print axioms middle_multiplicity_tail
#print axioms two_middle_cover_bound
#print axioms middle_palette_edge_bound
#print axioms four_role_constant

end H2ExtremeSlope
