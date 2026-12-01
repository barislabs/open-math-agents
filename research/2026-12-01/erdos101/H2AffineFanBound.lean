import OMAReductions.R_Erdos101_erdos_101_R40
import H2ExtremeSlope

/-!
# The least-slope counting bound for actual affine lines

AI agents by Baris Ari.

Choose one dot per role on each line. A projective chart makes the chosen roles
ordered. Charge each line to its outer pair and use the existing least-slope
bound. The covectors are the exact representation assumed in R40.H2.
-/

namespace H2AffineFanBound

open EuclideanGeometry H2ExtremeSlope
open scoped Classical

private abbrev Line := AffineSubspace ℝ ℝ²

/-- An affine projective chart away from the vertical line through `cut`. -/
noncomputable def chart (cut : ℝ) (p : ℝ²) : Point :=
  ((cut - p 0)⁻¹, p 1 / (cut - p 0))

/-- The chart distinguishes all points away from its pole. -/
theorem chart_injective (cut : ℝ) : Set.InjOn (chart cut) {p | p 0 ≠ cut} := by
  intro p hp q _ heq
  have hx : p 0 = q 0 := by
    have h := inv_injective (congrArg Prod.fst heq)
    exact sub_right_inj.mp h
  have hy : p 1 = q 1 := by
    have h := congrArg Prod.snd heq
    change p 1 / (cut - p 0) = q 1 / (cut - q 0) at h
    rw [← hx] at h
    exact (div_left_inj' (sub_ne_zero.mpr hp.symm)).mp h
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Exact chart form of an affine line equation. -/
private theorem chart_equation {cut a b c : ℝ} {p : ℝ²} (hp : p 0 ≠ cut) :
    a * p 0 + b * p 1 + c = 0 ↔
      (a * cut + c) * (chart cut p).1 + b * (chart cut p).2 = a := by
  have hn : cut - p 0 ≠ 0 := sub_ne_zero.mpr hp.symm
  change _ ↔ (a * cut + c) * (cut - p 0)⁻¹ + b * (p 1 / (cut - p 0)) = a
  rw [← div_eq_mul_inv, ← mul_div_assoc, ← add_div, div_eq_iff hn]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- With distinct transformed abscissae, incidence is an exact slope test. -/
private theorem chart_line {cut a b c : ℝ} {L : Line}
    (rep : 0 < a ^ 2 + b ^ 2 ∧ ∀ p : ℝ², p ∈ L ↔ a * p 0 + b * p 1 + c = 0)
    {p q : ℝ²} (hp : p 0 ≠ cut) (hq : q 0 ≠ cut) (hpL : p ∈ L) (hqL : q ∈ L)
    (hne : (chart cut p).1 ≠ (chart cut q).1) :
    ∀ {z : ℝ²}, z 0 ≠ cut →
      (z ∈ L ↔ (chart cut z).2 - (chart cut p).2 =
        ((chart cut z).1 - (chart cut p).1) * slope (chart cut p, chart cut q)) := by
  let k := a * cut + c
  let P := chart cut p
  let Q := chart cut q
  have pEq : k * P.1 + b * P.2 = a := (chart_equation hp).mp ((rep.2 p).mp hpL)
  have qEq : k * Q.1 + b * Q.2 = a := (chart_equation hq).mp ((rep.2 q).mp hqL)
  have hb : b ≠ 0 := by
    intro hz
    have prod : k * (P.1 - Q.1) = 0 := by linear_combination pEq - qEq - (P.2 - Q.2) * hz
    have hk := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr hne)
    rw [hk, hz] at pEq
    have ha : a = 0 := by simpa using pEq.symm
    simp [ha, hz] at rep
  have hm : slope (P, Q) = -k / b := by
    change (Q.2 - P.2) / (Q.1 - P.1) = -k / b
    apply (div_eq_div_iff (sub_ne_zero.mpr hne.symm) hb).2
    linear_combination qEq - pEq
  intro z hz
  let Z := chart cut z
  rw [rep.2, chart_equation hz]
  change k * Z.1 + b * Z.2 = a ↔ Z.2 - P.2 = (Z.1 - P.1) * slope (P, Q)
  rw [hm, ← mul_div_assoc, eq_div_iff hb]
  constructor <;> intro h
  · linear_combination h - pEq
  · linear_combination h + pEq

/-- Points used by the counting argument are off the pole and in role order. -/
def OrderedInChart (cut : ℝ) (X M Y : Finset ℝ²) : Prop :=
  (∀ p ∈ X ∪ M ∪ Y, p 0 ≠ cut) ∧
  (∀ p ∈ X, ∀ m ∈ M, (chart cut p).1 < (chart cut m).1) ∧
  (∀ m ∈ M, ∀ q ∈ Y, (chart cut m).1 < (chart cut q).1)

/-- Every first coordinate in `X` is below every first coordinate in `Y`. -/
def Before (X Y : Finset ℝ²) : Prop := ∀ p ∈ X, ∀ q ∈ Y, p 0 < q 0

/-- Two nonempty finite separated sets have a cut strictly between them. -/
private theorem exists_cut {X Y : Finset ℝ²} (hX : X.Nonempty) (hY : Y.Nonempty)
    (h : Before X Y) : ∃ cut : ℝ, (∀ p ∈ X, p 0 < cut) ∧ (∀ q ∈ Y, cut < q 0) := by
  obtain ⟨p, hp, pmax⟩ := X.exists_max_image (fun z => z 0) hX
  obtain ⟨q, hq, qmin⟩ := Y.exists_min_image (fun z => z 0) hY
  obtain ⟨cut, hcP, hcQ⟩ := exists_between (h _ hp _ hq)
  exact ⟨cut, fun z hz => (pmax z hz).trans_lt hcP, fun z hz => hcQ.trans_le (qmin z hz)⟩

/-- The chart is strictly increasing to the left of its pole. -/
private theorem chart_left {cut : ℝ} {p q : ℝ²} (h : p 0 < q 0) (hq : q 0 < cut) :
    (chart cut p).1 < (chart cut q).1 :=
  (inv_lt_inv₀ (sub_pos.mpr (h.trans hq)) (sub_pos.mpr hq)).2 (sub_lt_sub_left h cut)

/-- The chart is strictly increasing to the right of its pole. -/
private theorem chart_right {cut : ℝ} {p q : ℝ²} (h : p 0 < q 0) (hp : cut < p 0) :
    (chart cut p).1 < (chart cut q).1 :=
  (inv_lt_inv_of_neg (sub_neg.mpr hp) (sub_neg.mpr (hp.trans h))).2 (sub_lt_sub_left h cut)

/-- Across the pole, the right side of the original drawing comes first. -/
private theorem chart_across {cut : ℝ} {p q : ℝ²} (hp : cut < p 0) (hq : q 0 < cut) :
    (chart cut p).1 < (chart cut q).1 :=
  (inv_lt_zero'.2 (sub_neg.mpr hp)).trans (inv_pos.2 (sub_pos.mpr hq))

/-- The three cyclic role orders are all available to the fan bound. -/
theorem cyclic_charts {X M Y : Finset ℝ²} (hX : X.Nonempty) (hM : M.Nonempty)
    (hY : Y.Nonempty) (hXM : Before X M) (hMY : Before M Y) :
    (∃ cut, OrderedInChart cut X M Y) ∧ (∃ cut, OrderedInChart cut M Y X) ∧
      (∃ cut, OrderedInChart cut Y X M) := by
  classical
  obtain ⟨p, hp⟩ := hM
  obtain ⟨q, hq, ymax⟩ := Y.exists_max_image (fun z => z 0) hY
  have xBeforeY : Before X Y := fun x hx y hy => (hXM x hx p hp).trans (hMY p hp y hy)
  have ylt (y : ℝ²) (hy : y ∈ Y) : y 0 < q 0 + 1 := (ymax y hy).trans_lt (lt_add_one _)
  have mlt (m : ℝ²) (hm : m ∈ M) : m 0 < q 0 + 1 := (hMY m hm q hq).trans (ylt q hq)
  have xlt (x : ℝ²) (hx : x ∈ X) : x 0 < q 0 + 1 := (xBeforeY x hx q hq).trans (ylt q hq)
  obtain ⟨cut₁, xlt₁, mgt₁⟩ := exists_cut hX ⟨p, hp⟩ hXM
  obtain ⟨cut₂, mlt₂, ygt₂⟩ := exists_cut ⟨p, hp⟩ hY hMY
  have ygt₁ (y : ℝ²) (hy : y ∈ Y) : cut₁ < y 0 := (mgt₁ p hp).trans (hMY p hp y hy)
  have xlt₂ (x : ℝ²) (hx : x ∈ X) : x 0 < cut₂ := (hXM x hx p hp).trans (mlt₂ p hp)
  refine ⟨⟨q 0 + 1, ?_, ?_, ?_⟩, ⟨cut₁, ?_, ?_, ?_⟩, ⟨cut₂, ?_, ?_, ?_⟩⟩
  · intro z hz
    simp only [Finset.mem_union] at hz
    rcases hz with (hx | hm) | hy
    · exact (xlt z hx).ne
    · exact (mlt z hm).ne
    · exact (ylt z hy).ne
  · exact fun x hx m hm => chart_left (hXM x hx m hm) (mlt m hm)
  · exact fun m hm y hy => chart_left (hMY m hm y hy) (ylt y hy)
  · intro z hz
    simp only [Finset.mem_union] at hz
    rcases hz with (hm | hy) | hx
    · exact (mgt₁ z hm).ne'
    · exact (ygt₁ z hy).ne'
    · exact (xlt₁ z hx).ne
  · exact fun m hm y hy => chart_right (hMY m hm y hy) (mgt₁ m hm)
  · exact fun y hy x hx => chart_across (ygt₁ y hy) (xlt₁ x hx)
  · intro z hz
    simp only [Finset.mem_union] at hz
    rcases hz with (hy | hx) | hm
    · exact (ygt₂ z hy).ne'
    · exact (xlt₂ z hx).ne
    · exact (mlt₂ z hm).ne
  · exact fun y hy x hx => chart_across (ygt₂ y hy) (xlt₂ x hx)
  · exact fun x hx m hm => chart_left (hXM x hx m hm) (mlt₂ m hm)

/-- The middle-palette bound for R40's genuine four-point lines in an ordered chart. -/
theorem affine_middle_palette_bound (S X M Y : Finset ℝ²) (B : Finset Line)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (a b c : Line → ℝ)
    (rep : ∀ L ∈ B, 0 < (a L) ^ 2 + (b L) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ a L * p 0 + b L * p 1 + c L = 0)
    (touch : ∀ L ∈ B, ∃ p ∈ X, ∃ m ∈ M, ∃ q ∈ Y, p ∈ L ∧ m ∈ L ∧ q ∈ L)
    (cut : ℝ) (ordered : OrderedInChart cut X M Y)
    (t : ℕ) (htX : t ≤ X.card) (htY : t ≤ Y.card) :
    B.card + t * (X.card + Y.card) ≤ X.card * Y.card + t * (t + M.card) := by
  classical
  obtain ⟨pole, left, right⟩ := ordered
  have data : ∀ L : ↥B, ∃ p ∈ X, ∃ m ∈ M, ∃ q ∈ Y,
      p ∈ (L : Line) ∧ m ∈ (L : Line) ∧ q ∈ (L : Line) := fun L => touch L L.2
  choose p hp m hm q hq pon mon qon using data
  let F := chart cut
  let edge : ↥B → Edge := fun L => (F (p L), F (q L))
  have pPole (L : ↥B) : p L 0 ≠ cut := pole _ (by simp [hp L])
  have mPole (L : ↥B) : m L 0 ≠ cut := pole _ (by simp [hm L])
  have qPole (L : ↥B) : q L 0 ≠ cut := pole _ (by simp [hq L])
  have between (L : ↥B) : (F (p L)).1 < (F (m L)).1 ∧ (F (m L)).1 < (F (q L)).1 :=
    ⟨left _ (hp L) _ (hm L), right _ (hm L) _ (hq L)⟩
  have sep (L : ↥B) : (F (p L)).1 < (F (q L)).1 := (between L).1.trans (between L).2
  have graph (L : ↥B) {z : ℝ²} (hz : z 0 ≠ cut) :
      z ∈ (L : Line) ↔ (F z).2 - (F (p L)).2 =
        ((F z).1 - (F (p L)).1) * slope (edge L) :=
    chart_line (rep L L.2) (pPole L) (qPole L) (pon L) (qon L) (sep L).ne hz
  have eqLine (L K : ↥B) (hP : p K ∈ (L : Line)) (hQ : q K ∈ (L : Line)) : L = K := by
    have hne : p K ≠ q K := fun h => (sep K).ne (congrArg (fun z => (F z).1) h)
    apply Subtype.ext
    exact (OMA.R_Erdos101_erdos_101_R40.line_through (hB L L.2) hP hQ hne).symm.trans
      (OMA.R_Erdos101_erdos_101_R40.line_through (hB K K.2) (pon K) (qon K) hne)
  have edgeInj : Function.Injective edge := by
    intro L K heq
    have eP := chart_injective cut (pPole L) (pPole K) (congrArg Prod.fst heq)
    have eQ := chart_injective cut (qPole L) (qPole K) (congrArg Prod.snd heq)
    exact eqLine L K (eP ▸ pon L) (eQ ▸ qon L)
  let E := Finset.univ.image edge
  let mid := Function.extend edge (fun L => F (m L)) (fun _ => (0, 0))
  have midEq (L : ↥B) : mid (edge L) = F (m L) := edgeInj.extend_apply ..
  have imageCard (A : Finset ℝ²) (hA : A ⊆ X ∪ M ∪ Y) :
      (A.image F).card = A.card :=
    Finset.card_image_of_injOn fun u hu v hv heq =>
      chart_injective cut (pole u (hA hu)) (pole v (hA hv)) heq
  have xcard := imageCard X (by intro u hu; simp [hu])
  have ycard := imageCard Y (by intro u hu; simp [hu])
  have mcard := imageCard M (by intro u hu; simp [hu])
  have ecard : E.card = B.card := by
    simp [E, Finset.card_image_of_injective _ edgeInj]
  have sub : E ⊆ X.image F ×ˢ Y.image F := by
    intro e he
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (hp L),
      Finset.mem_image_of_mem _ (hq L)⟩
  have valid : ∀ e ∈ E, mid e ∈ M.image F ∧ hits e (mid e) := by
    intro e he
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    rw [midEq L]
    have hmEq := (graph L (mPole L)).mp (mon L)
    have hqEq := (graph L (qPole L)).mp (qon L)
    refine ⟨Finset.mem_image_of_mem _ (hm L), (between L).1, (between L).2, hmEq, ?_⟩
    change (F (q L)).2 - (F (m L)).2 = ((F (q L)).1 - (F (m L)).1) * slope (edge L)
    linear_combination hqEq - hmEq
  have distinct : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      (e.1 = f.1 ∨ e.2 = f.2) → slope e ≠ slope f := by
    intro e he f hf ne shared hs
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hf
    have hqL := (graph L (qPole L)).mp (qon L)
    have hqK := (graph K (qPole K)).mp (qon K)
    rw [← hs] at hqK
    have intercept : (F (p K)).2 - (F (p L)).2 =
        ((F (p K)).1 - (F (p L)).1) * slope (edge L) := by
      rcases shared with h | h
      · change F (p L) = F (p K) at h
        rw [h, sub_self, sub_self, zero_mul]
      · change F (q L) = F (q K) at h
        rw [h] at hqL
        linear_combination hqL - hqK
    have other : q K ∈ (L : Line) := (graph L (qPole K)).mpr (by
      linear_combination hqK + intercept)
    exact ne (congrArg edge (eqLine L K ((graph L (pPole K)).mpr intercept) other))
  simpa only [xcard, ycard, mcard, ecard] using
    middle_palette_edge_bound _ _ _ E mid sub valid distinct t
      (xcard ▸ htX) (ycard ▸ htY)

/-- Balanced roles leave at least `⌊s²/4⌋` holes in the board of outer pairs. -/
theorem balanced_roles_bound (S X M Y : Finset ℝ²) (B : Finset Line)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (a b c : Line → ℝ)
    (rep : ∀ L ∈ B, 0 < (a L) ^ 2 + (b L) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ a L * p 0 + b L * p 1 + c L = 0)
    (touch : ∀ L ∈ B, ∃ p ∈ X, ∃ m ∈ M, ∃ q ∈ Y, p ∈ L ∧ m ∈ L ∧ q ∈ L)
    (hXM : Before X M) (hMY : Before M Y)
    (s : ℕ) (hx : X.card = s) (hm : M.card = s) (hy : Y.card = s) :
    4 * B.card ≤ 3 * s ^ 2 + 1 := by
  by_cases hs : s = 0
  · have hempty : X = ∅ := Finset.card_eq_zero.mp (hx.trans hs)
    have hcard : B.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (by
      intro L hL
      obtain ⟨p, hp, _⟩ := touch L hL
      simp [hempty] at hp))
    simp [hcard]
  have nonempty (A : Finset ℝ²) (hA : A.card = s) : A.Nonempty :=
    Finset.card_pos.mp (hA.symm ▸ Nat.pos_of_ne_zero hs)
  obtain ⟨⟨cut, order⟩, _, _⟩ := cyclic_charts (nonempty X hx) (nonempty M hm)
    (nonempty Y hy) hXM hMY
  let t := s / 2
  have ht : t ≤ s := Nat.div_le_self s 2
  have count := affine_middle_palette_bound S X M Y B hB a b c rep touch cut order t
    (hx.symm ▸ ht) (hy.symm ▸ ht)
  rw [hx, hm, hy] at count
  have parity : s = 2 * t ∨ s = 2 * t + 1 := by dsimp [t]; omega
  rcases parity with heven | hodd
  · rw [heven] at count ⊢
    nlinarith only [count]
  · rw [hodd] at count ⊢
    nlinarith only [count]

#print axioms affine_middle_palette_bound
#print axioms cyclic_charts
#print axioms balanced_roles_bound
#print axioms OMA.R_Erdos101_erdos_101_R40.pair_bound

end H2AffineFanBound
