import OMAStatements.S_oeis_a336744

/-!
Credit: AI agents by Baris Ari (@barislabs)

Order a two-digit 2-cycle by its two values. The units digits are in the reverse
order of the leading digits. Write their positive differences as d*r and d*s
with r and s coprime. Subtracting the cycle equations makes the shifted digit
sums proportional to (s,r). Adding them gives the quadratic in the common
multiplier k. Parity and four endpoint inequalities reconstruct valid digits.
-/

namespace OMA.A336744TwoDigit

open OMA.S_oeis_a336744

/-- A two-cycle listed in increasing order, with both states having two digits. -/
def TwoDigitCycle (b m n : ℕ) : Prop :=
  b ≤ m ∧ m < b ^ 2 ∧ b ≤ n ∧ n < b ^ 2 ∧ m < n ∧ Ssq b m = n ∧ Ssq b n = m

/-- Primitive differences, exact digit conditions, and the remaining quadratic. -/
def Parameters (b r s d k : ℕ) : Prop :=
  0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ 0 < d ∧ 0 < k ∧
    1 + d * r ≤ k * s ∧ k * s + d * r < 2 * b + 1 ∧
    b + d * s + 2 ≤ k * r ∧ k * r + d * s < 3 * b ∧
    (k * s + d * r) % 2 = 1 ∧ (k * r + d * s) % 2 = b % 2 ∧
    (r ^ 2 + s ^ 2) * (k ^ 2 + d ^ 2) + 3 * (b ^ 2 + 1) = 4 * k * (s + b * r)

/-- The square to test when choosing the multiplier from the other parameters. -/
def discriminant (b r s d : ℕ) : ℤ :=
  let N := (r : ℤ) ^ 2 + (s : ℤ) ^ 2
  4 * ((s : ℤ) + (b : ℤ) * r) ^ 2 -
    N * (3 * ((b : ℤ) ^ 2 + 1) + N * (d : ℤ) ^ 2)

/-- Both possible multipliers arise from signed square roots of the discriminant. -/
theorem quadratic_iff_square {b r s d k : ℕ} (hr : 0 < r) :
    (r ^ 2 + s ^ 2) * (k ^ 2 + d ^ 2) + 3 * (b ^ 2 + 1) = 4 * k * (s + b * r) ↔
    ∃ z : ℤ, z ^ 2 = discriminant b r s d ∧
      ((r : ℤ) ^ 2 + (s : ℤ) ^ 2) * k = 2 * ((s : ℤ) + (b : ℤ) * r) + z := by
  zify at hr ⊢
  let N := (r : ℤ) ^ 2 + (s : ℤ) ^ 2
  have hN : N ≠ 0 := by dsimp [N]; positivity
  constructor
  · intro h
    refine ⟨N * k - 2 * ((s : ℤ) + (b : ℤ) * r), ?_, by ring⟩
    dsimp [discriminant, N]
    linear_combination ((r : ℤ) ^ 2 + (s : ℤ) ^ 2) * h
  · rintro ⟨z, hz, hroot⟩
    have hz' : z = N * k - 2 * ((s : ℤ) + (b : ℤ) * r) := by linarith only [hroot]
    rw [hz'] at hz
    dsimp [discriminant, N] at hz
    apply mul_left_cancel₀ hN
    dsimp [N]
    linear_combination hz

/-- Recover both cycle states from their primitive parameters. -/
def states (b r s d k : ℕ) : ℕ × ℕ :=
  let u := (k * s - (1 + d * r)) / 2
  let y := (k * r - (b + d * s)) / 2
  (u + d * r + b * y, u + b * (y + d * s))

/-- A valid two-digit expansion has digit-square sum given by its two digits. -/
theorem ssq_two {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b)
    (hy : 0 < y) (hyb : y < b) : Ssq b (x + b * y) = x ^ 2 + y ^ 2 := by
  simp [Ssq, Nat.digits_add b (by omega) x y hx (Or.inr hy.ne'),
    Nat.digits_of_lt b y hy.ne' hyb]

/-- Valid ordered digits certify an ordered two-digit cycle. -/
theorem of_digits {b x y u v : ℕ} (hb : 2 ≤ b) (hux : u < x)
    (hx : x < b) (hy : 0 < y) (hyv : y < v) (hv : v < b)
    (h₁ : x ^ 2 + y ^ 2 = u + b * v) (h₂ : u ^ 2 + v ^ 2 = x + b * y) :
    TwoDigitCycle b (x + b * y) (u + b * v) := by
  have hspan (z w : ℕ) (hz : z < b) (hw : w < b) : z + b * w < b ^ 2 := by
    have h := Nat.mul_le_mul_left b (show w + 1 ≤ b by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    simpa [pow_two] using (show z + b * w < b * b by omega)
  have horder := Nat.mul_le_mul_left b (show y + 1 ≤ v by omega)
  rw [Nat.mul_add, Nat.mul_one] at horder
  refine ⟨?_, hspan x y hx (hyv.trans hv), ?_, hspan u v (hux.trans hx) hv, ?_,
    (ssq_two hb hx hy (hyv.trans hv)).trans h₁,
    (ssq_two hb (hux.trans hx) (hy.trans hyv) hv).trans h₂⟩
  · have := Nat.mul_le_mul_left b hy
    omega
  · have := Nat.mul_le_mul_left b (hy.trans hyv).le
    omega
  · omega

/-- Adding and subtracting the cycle equations gives a shifted norm and an orthogonality. -/
private theorem cycle_equations (b u y p q : ℕ) :
    ((u + p) ^ 2 + y ^ 2 = u + b * (y + q) ∧
      u ^ 2 + (y + q) ^ 2 = u + p + b * y) ↔
    ((2 * (u : ℤ) + p - 1) ^ 2 + (2 * (y : ℤ) + q - b) ^ 2 +
        (p : ℤ) ^ 2 + (q : ℤ) ^ 2 = (b : ℤ) ^ 2 + 1 ∧
      p * (2 * u + p + 1) = q * (2 * y + q + b)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    zify at h₁ h₂
    constructor
    · linear_combination 2 * h₁ + 2 * h₂
    · zify
      linear_combination h₁ - h₂
  · rintro ⟨hnorm, horth⟩
    zify at horth
    constructor <;> zify <;> apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    · linear_combination hnorm + 2 * horth
    · linear_combination hnorm - 2 * horth

/-- Dividing the two differences by their gcd gives the primitive direction. -/
private theorem primitive {p q A B : ℕ} (hp : 0 < p) (hq : 0 < q) (hB : 0 < B)
    (h : p * A = q * B) :
    ∃ r s d k : ℕ, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ 0 < d ∧ 0 < k ∧
      p = d * r ∧ q = d * s ∧ A = k * s ∧ B = k * r := by
  let d := p.gcd q
  let r := p / d
  let s := q / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hc : Nat.Coprime r s := Nat.gcd_div_gcd_div_gcd_of_pos_left hp
  have hr : p = d * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm
  have hs : q = d * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm
  have hrp : 0 < r := Nat.pos_of_ne_zero fun hz => hp.ne' (by simpa [hz] using hr)
  have hsp : 0 < s := Nat.pos_of_ne_zero fun hz => hq.ne' (by simpa [hz] using hs)
  rw [hr, hs, mul_assoc, mul_assoc] at h
  have hcross := (Nat.mul_left_cancel_iff hd).mp h
  obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left (show r ∣ s * B from ⟨A, hcross.symm⟩)
  have hkp : 0 < k := Nat.pos_of_ne_zero fun hz => hB.ne' (by simpa [hz] using hk)
  have hA : A = k * s := by
    apply (Nat.mul_left_cancel_iff hrp).mp
    rw [hcross, hk]
    ac_rfl
  exact ⟨r, s, d, k, hrp, hsp, hc, hd, hkp, hr, hs, hA, hk.trans (mul_comm r k)⟩

/-- Substituting the primitive parameters into the norm leaves one quadratic equation. -/
private theorem parameter_equation (b u y r s d k : ℕ)
    (hA : 2 * u + d * r + 1 = k * s) (hB : 2 * y + d * s + b = k * r) :
    ((2 * (u : ℤ) + (d : ℤ) * r - 1) ^ 2 +
        (2 * (y : ℤ) + (d : ℤ) * s - b) ^ 2 +
        ((d : ℤ) * r) ^ 2 + ((d : ℤ) * s) ^ 2 = (b : ℤ) ^ 2 + 1) ↔
      (r ^ 2 + s ^ 2) * (k ^ 2 + d ^ 2) + 3 * (b ^ 2 + 1) = 4 * k * (s + b * r) := by
  zify at hA hB ⊢
  have hA' : 2 * (u : ℤ) + (d : ℤ) * r - 1 = (k : ℤ) * s - 2 := by
    linarith only [hA]
  have hB' : 2 * (y : ℤ) + (d : ℤ) * s - b = (k : ℤ) * r - 2 * b := by
    linarith only [hB]
  rw [hA', hB']
  constructor <;> intro h <;> linear_combination h

/-- The parameters describe exactly all distinct two-digit 2-cycles, up to rotation. -/
theorem cycle_iff_parameters {b m n : ℕ} (hb : 2 ≤ b) :
    TwoDigitCycle b m n ↔ ∃ r s d k, Parameters b r s d k ∧ (m, n) = states b r s d k := by
  constructor
  · rintro ⟨hmb, hmb₂, hnb, hnb₂, hmn, h₁, h₂⟩
    let x := m % b
    let y := m / b
    let u := n % b
    let v := n / b
    have hb₀ : 0 < b := by omega
    have hx : x < b := Nat.mod_lt m hb₀
    have hu : u < b := Nat.mod_lt n hb₀
    have hy : 0 < y := Nat.div_pos hmb hb₀
    have hv : 0 < v := Nat.div_pos hnb hb₀
    have hyb : y < b := (Nat.div_lt_iff_lt_mul hb₀).2 (by simpa [pow_two] using hmb₂)
    have hvb : v < b := (Nat.div_lt_iff_lt_mul hb₀).2 (by simpa [pow_two] using hnb₂)
    have hm : x + b * y = m := Nat.mod_add_div m b
    have hn : u + b * v = n := Nat.mod_add_div n b
    rw [← hm, ssq_two hb hx hy hyb, ← hn] at h₁
    rw [← hn, ssq_two hb hu hv hvb, ← hm] at h₂
    have hyv : y ≤ v := Nat.div_le_div_right hmn.le
    have hux : u < x := by
      by_contra! hxu
      have hle : x ^ 2 + y ^ 2 ≤ u ^ 2 + v ^ 2 := by gcongr
      omega
    have hyv' : y < v := by
      by_contra! h
      have hEq := hyv.antisymm h
      rw [hEq] at hm
      omega
    obtain ⟨p, hpEq⟩ : ∃ p, x = u + p := ⟨x - u, by omega⟩
    obtain ⟨q, hqEq⟩ : ∃ q, v = y + q := ⟨v - y, by omega⟩
    rw [hpEq, hqEq] at h₁ h₂
    rw [hpEq] at hm hx hux
    rw [hqEq] at hn hvb hyv'
    obtain ⟨hnorm, horth⟩ := (cycle_equations b u y p q).1 ⟨h₁, h₂⟩
    obtain ⟨r, s, d, k, hr, hs, hc, hd, hk, rfl, rfl, hA, hB⟩ :=
      primitive (by omega) (by omega) (by omega) horth
    refine ⟨r, s, d, k, ⟨hr, hs, hc, hd, hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact (parameter_equation b u y r s d k hA hB).1 (by simpa using hnorm)
    · have hu' : (k * s - (1 + d * r)) / 2 = u := by omega
      have hy' : (k * r - (b + d * s)) / 2 = y := by omega
      rw [states, hu', hy']
      exact Prod.ext hm.symm hn.symm
  · rintro ⟨r, s, d, k, ⟨hr, hs, _, hd, _, hlo, hhi, hlo', hhi', hpar, hpar', hquad⟩,
      heq⟩
    let u := (k * s - (1 + d * r)) / 2
    let y := (k * r - (b + d * s)) / 2
    have hu : 2 * u + d * r + 1 = k * s := by dsimp [u]; omega
    have hy : 2 * y + d * s + b = k * r := by dsimp [y]; omega
    have hnorm := (parameter_equation b u y r s d k hu hy).2 hquad
    have horth : (d * r) * (2 * u + d * r + 1) = (d * s) * (2 * y + d * s + b) := by
      rw [hu, hy]
      ring
    obtain ⟨h₁, h₂⟩ := (cycle_equations b u y (d * r) (d * s)).2 (by
      push_cast
      exact ⟨hnorm, horth⟩)
    have hₘ := congrArg Prod.fst heq
    have hₙ := congrArg Prod.snd heq
    change m = u + d * r + b * y at hₘ
    change n = u + b * (y + d * s) at hₙ
    rw [hₘ, hₙ]
    have hp := Nat.mul_pos hd hr
    have hq := Nat.mul_pos hd hs
    exact of_digits hb (by omega) (by omega) (by omega) (by omega) (by omega) h₁ h₂

end OMA.A336744TwoDigit

#print axioms OMA.A336744TwoDigit.cycle_iff_parameters
#print axioms OMA.A336744TwoDigit.quadratic_iff_square
