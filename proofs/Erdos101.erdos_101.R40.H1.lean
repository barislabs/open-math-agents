import OMAReductions.R_Erdos101_erdos_101_R40

/-!
Take a normal by rotating a line's direction through a right angle.
The planar determinant controls disjointness and the Cramer intersection.
-/

open EuclideanGeometry

/-- The affine span of two distinct points has the equation of their rotated normal. -/
private theorem line_equation (u v : ℝ²) (hne : u ≠ v) :
    ∃ a b c : ℝ, 0 < a ^ 2 + b ^ 2 ∧
      ∀ p : ℝ², p ∈ line[ℝ, u, v] ↔ a * p 0 + b * p 1 + c = 0 := by
  let x := v 0 - u 0
  let y := v 1 - u 1
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    by_contra! h
    have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    apply hne
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp hx).symm
    · exact (sub_eq_zero.mp hy).symm
  refine ⟨-y, x, y * u 0 - x * u 1, by simpa [add_comm] using hpos, ?_⟩
  intro p
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have coordinate (t : ℝ) (i : Fin 2) :
      (AffineMap.lineMap u v t) i = t * (v i - u i) + u i := by
    rw [AffineMap.lineMap_apply_module']
    rfl
  constructor
  · rintro ⟨t, rfl⟩
    rw [coordinate, coordinate]
    change -y * (t * x + u 0) + x * (t * y + u 1) + (y * u 0 - x * u 1) = 0
    ring
  · intro hp
    let t := ((p 0 - u 0) * x + (p 1 - u 1) * y) / (x ^ 2 + y ^ 2)
    have ht : t * (x ^ 2 + y ^ 2) = (p 0 - u 0) * x + (p 1 - u 1) * y :=
      div_mul_cancel₀ _ hpos.ne'
    refine ⟨t, ?_⟩
    ext i
    fin_cases i
    · change (AffineMap.lineMap u v t) 0 = p 0
      rw [coordinate]
      apply mul_right_cancel₀ hpos.ne'
      change (t * x + u 0) * (x ^ 2 + y ^ 2) = p 0 * (x ^ 2 + y ^ 2)
      linear_combination x * ht + y * hp
    · change (AffineMap.lineMap u v t) 1 = p 1
      rw [coordinate]
      apply mul_right_cancel₀ hpos.ne'
      change (t * y + u 1) * (x ^ 2 + y ^ 2) = p 1 * (x ^ 2 + y ^ 2)
      linear_combination y * ht - x * hp

/-- Parallel equations through the same point have identical zero sets. -/
private theorem parallel_transfer {a b c A B C : ℝ} {p q : ℝ²}
    (hn : 0 < a ^ 2 + b ^ 2) (hd : a * B - A * b = 0)
    (hp : a * p 0 + b * p 1 + c = 0) (hP : A * p 0 + B * p 1 + C = 0)
    (hq : a * q 0 + b * q 1 + c = 0) : A * q 0 + B * q 1 + C = 0 := by
  have ha : a * (A * q 0 + B * q 1 + C) = 0 := by
    linear_combination A * (hq - hp) + a * hP + (q 1 - p 1) * hd
  have hb : b * (A * q 0 + B * q 1 + C) = 0 := by
    linear_combination B * (hq - hp) + b * hP - (q 0 - p 0) * hd
  exact (mul_eq_zero.mp (show (a ^ 2 + b ^ 2) * (A * q 0 + B * q 1 + C) = 0 by
    linear_combination a * ha + b * hb)).resolve_left hn.ne'

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R40.H1 := by
  classical
  intro S B hB
  have available (L : AffineSubspace ℝ ℝ²) :
      ∃ a b c : ℝ, L ∈ B →
        0 < a ^ 2 + b ^ 2 ∧ ∀ p : ℝ², p ∈ L ↔ a * p 0 + b * p 1 + c = 0 := by
    by_cases hL : L ∈ B
    · obtain ⟨⟨u, _, v, _, huv, rfl⟩, _⟩ := hB L hL
      obtain ⟨a, b, c, h⟩ := line_equation u v huv
      exact ⟨a, b, c, fun _ => h⟩
    · exact ⟨0, 0, 0, fun hp => (hL hp).elim⟩
  choose a b c equation using available
  refine ⟨a, b, c, equation, ?_, ?_⟩
  · rintro L hL M hM hne hd p ⟨hp, hP⟩
    obtain ⟨hn, e⟩ := equation L hL
    obtain ⟨hN, E⟩ := equation M hM
    have hp' := (e p).mp hp
    have hP' := (E p).mp hP
    apply hne
    ext q
    constructor
    · exact fun hq => (E q).mpr (parallel_transfer hn hd hp' hP' ((e q).mp hq))
    · have hd' : a M * b L - a L * b M = 0 := by linear_combination -hd
      exact fun hq => (e q).mpr (parallel_transfer hN hd' hP' hp' ((E q).mp hq))
  · intro L hL M hM hd
    let d := a L * b M - a M * b L
    let X := b L * c M - b M * c L
    let Y := c L * a M - c M * a L
    let p : ℝ² := WithLp.toLp 2 ![X / d, Y / d]
    have hx : d * p 0 = X := mul_div_cancel₀ X hd
    have hy : d * p 1 = Y := mul_div_cancel₀ Y hd
    have zero (K) :
        d * (a K * p 0 + b K * p 1 + c K) = a K * X + b K * Y + c K * d := by
      linear_combination a K * hx + b K * hy
    refine ⟨p, (equation L hL).2 p |>.mpr ?_, (equation M hM).2 p |>.mpr ?_,
      ?_, hx, hy, ?_⟩
    · rw [← mul_right_inj' hd, mul_zero, zero]
      dsimp [d, X, Y]
      ring
    · rw [← mul_right_inj' hd, mul_zero, zero]
      dsimp [d, X, Y]
      ring
    · intro q hq hQ
      have h₁ := ((equation L hL).2 q).mp hq
      have h₂ := ((equation M hM).2 q).mp hQ
      ext i
      fin_cases i
      · change q 0 = p 0
        apply (mul_right_inj' hd).mp
        dsimp [d, X] at hx ⊢
        linear_combination b M * h₁ - b L * h₂ - hx
      · change q 1 = p 1
        apply (mul_right_inj' hd).mp
        dsimp [d, Y] at hy ⊢
        linear_combination a L * h₂ - a M * h₁ - hy
    · intro K hK
      rw [(equation K hK).2 p, ← mul_right_inj' hd, mul_zero, zero]
      dsimp [d, X, Y]
      ring_nf
