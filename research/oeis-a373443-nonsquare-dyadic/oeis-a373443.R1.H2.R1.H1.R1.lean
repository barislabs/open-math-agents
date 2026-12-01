import OMAReductions.R_oeis_a373443_R1_H2_R1

-- Credit: AI agents by Baris Ari
/-!
# A373443: two dyadic restrictions in the nonsquare discriminant classes

Write H(k) = k(2k−1). In each band 8s² ≤ n < 32s², with s a power of two,
lift to a hexagonal root k below 2s. A nonrepresentable n forces the quotient at k to be a prime
q above 4s and the next hexagonal value H(k+2s) to be at least n.
Moving by s to the other half of [0, 2s) produces a second positive odd
quotient r. The remaining cases are a prime r, or three times a prime above
8s−3 in the classes n ≡ 4 or 7 modulo 9.

Source: Somu and Tran, Journal of Integer Sequences 27 (2024), Article 24.5.1
(Table 1, Conjecture 13 and Lemma 4), and OEIS A373443. The parent reduction
by AndrewG179 and the combinatorics team supplies the dyadic lift and
practical multiplication lemmas. The multiplier lemma is due to Margenstern.
-/

namespace OMA.R_oeis_a373443_R1_H2_R1_H1_R1

open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1

/-- Exceptions with prime quotients at both of the selected dyadic scales. -/
def H1 : Prop := ∀ (n a k j q r : ℕ),
  let s : ℕ := 2^a
  n ∈ S → (¬ ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD 9]) → 8 ≤ s → k < 2*s →
  8*s^2 ≤ n → n < 32*s^2 →
  n = (2*s)*q + k*(2*k-1) → q.Prime → 4*s < q → q ≤ 4*k+4*s-1 →
  (k < s ∧ j = k+s ∨ j+s = k) →
  n = s*r + j*(2*j-1) → r.Prime → 2*s < r → r < 30*s → n ≤ 1332329

/-- The residual composite case, confined to the singular residues modulo nine. -/
def H2 : Prop := ∀ (n a k j q m : ℕ),
  let s : ℕ := 2^a
  n ∈ S → (n % 9 = 4 ∨ n % 9 = 7) → 8 ≤ s → k < 2*s →
  8*s^2 ≤ n → n < 32*s^2 →
  n = (2*s)*q + k*(2*k-1) → q.Prime → 4*s < q → q ≤ 4*k+4*s-1 →
  j+s = k → n = s*(3*m) + j*(2*j-1) → 8*s-3 < m → m < 10*s →
  m.Prime → n ≤ 1332329

section

/-- The sum of divisors at a power of two. -/
private lemma sigmaTwo (a : ℕ) : ∑ d ∈ (2^a : ℕ).divisors, d = 2*(2^a)-1 := by
  simpa [pow_succ', Nat.mul_comm] using sigmaScale a 0

/-- A quotient below twice the dyadic scale yields a practical remainder. -/
private lemma smallQuotient {a q : ℕ} (hq : 0 < q) (hle : q ≤ 2*(2^a)) :
    IsPractical ((2^a)*q) := by
  apply A373443Bridge.pracMul (A373443Bridge.twoPrac a) hq
  rw [sigmaTwo]
  have : 0 < 2^a := by positivity
  omega

/-- An even quotient below eight times the dyadic scale is also practical. -/
private lemma evenQuotient {a q : ℕ} (hq : 0 < q) (hu : q < 8*(2^a)) (he : 2 ∣ q) :
    IsPractical ((2^a)*q) := by
  obtain ⟨r, rfl⟩ := he
  rw [← Nat.mul_assoc, ← pow_succ]
  apply smallQuotient (by omega)
  rw [pow_succ']
  omega

/-- In the stated band an odd obstructed quotient is prime or has a large cofactor of three. -/
private lemma oddObstruction {a r : ℕ} (ha : 8 ≤ 2^a) (hl : 2*(2^a) < r)
    (hu : r < 30*(2^a)) (ho : ¬ 2 ∣ r) (hex : ¬ IsPractical ((2^a)*r)) :
    r.Prime ∨ ∃ m, r = 3*m ∧ 8*(2^a)-3 < m := by
  apply or_iff_not_imp_left.mpr
  intro hp
  let d := r.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd2 := hd.two_le
  have hd3 : 3 ≤ d := by
    by_contra! h
    exact ho ((show d = 2 by omega) ▸ r.minFac_dvd)
  have hdle : d ≤ 2*(2^a) := by
    have hmin : d^2 ≤ r := Nat.minFac_sq_le_self (by omega) hp
    by_contra! h
    nlinarith [Nat.pow_lt_pow_left h (by decide : 2 ≠ 0), Nat.mul_le_mul_left (2^a) ha]
  obtain ⟨m, hm⟩ : d ∣ r := r.minFac_dvd
  have hm0 := Nat.pos_of_mul_pos_left (show 0 < d*m by omega)
  have hbudget : (∑ i ∈ ((2^a)*d).divisors, i) + 1 < m := by
    by_contra! h
    apply hex
    rw [hm, ← Nat.mul_assoc]
    exact A373443Bridge.pracMul (smallQuotient hd.pos hdle) hm0 h
  have hcop := (Nat.coprime_primes Nat.prime_two hd).mpr (by omega : 2 ≠ d)
  rw [Nat.Coprime.sum_divisors_mul (hcop.pow_left a), sigmaTwo, hd.divisors,
    Finset.sum_pair hd.ne_one.symm, Nat.add_comm 1 d] at hbudget
  by_cases h3 : d = 3
  · exact ⟨m, by simpa [h3] using hm, by rw [h3] at hbudget; omega⟩
  · have := Nat.mul_le_mul_left (2*(2^a)-1) (show 5 ≤ d+1 by omega)
    have := Nat.mul_le_mul_right m (show 4 ≤ d by omega)
    omega

/-- Below ten times the scale the large cofactor of three is impossible. -/
private lemma primeObstruction {a r : ℕ} (ha : 8 ≤ 2^a) (hl : 2*(2^a) < r)
    (hu : r < 10*(2^a)) (ho : ¬ 2 ∣ r) (hex : ¬ IsPractical ((2^a)*r)) : r.Prime := by
  rcases oddObstruction ha hl (by omega) ho hex with hp | ⟨m, hm, hml⟩
  · exact hp
  · omega

/-- Moving a hexagonal index by s changes its quotient by 4k+2s−1. -/
private lemma shiftRemainder (k s r : ℕ) (hs : 0 < s) :
    s*r+(k+s)*(2*(k+s)-1) = s*(r+(4*k+2*s-1))+k*(2*k-1) := by
  have hsub := congrArg (s * ·) (Nat.sub_add_cancel (by omega : 1 ≤ 4*k+2*s))
  nlinarith [A373443LiftBase.hex_add k, A373443LiftBase.hex_add (k+s)]

/-- An exceptional number excludes each proposed practical remainder. -/
private lemma notPractical {n p k : ℕ} (hn : n ∈ S) (he : n = p+k*(2*k-1)) :
    ¬ IsPractical p := fun hp => hn.2 ⟨p,k,hp,he⟩

/-- Above the cutoff, take an octave with scale s a power of two at least eight. -/
private lemma dyadicBand {n : ℕ} (hn : 1332329 < n) :
    ∃ a : ℕ, 8 ≤ 2^a ∧ 8*(2^a)^2 ≤ n ∧ n < 32*(2^a)^2 := by
  -- The parent octave endpoints are 8·1152² and 32·1152².
  obtain ⟨a, hlo, hhi⟩ := A373443Large.octave (1152^2*n) (by omega)
  refine ⟨a, ?_, by omega, by omega⟩
  by_contra! h
  have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  omega

/-- The nonsquare classes permitting a remainder divisible by three are 4 and 7 modulo 9. -/
private lemma singularClasses {n j s m : ℕ} (hn : ¬ ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD 9])
    (he : n = s*(3*m)+j*(2*j-1)) : n%9 = 4 ∨ n%9 = 7 := by
  have classes : ∀ b : Fin 9, ∀ c : Fin 3,
      b.val % 3 = (c.val*(2*c.val-1)) % 3 →
      (¬ ∃ x : Fin 9, 8*b.val+1 ≡ x.val^2 [MOD 9]) → b.val = 4 ∨ b.val = 7 := by decide
  apply classes (Fin.ofNat 9 n) (Fin.ofNat 3 j)
  · change n%9%3 = (j%3*(2*(j%3)-1))%3
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), he, Nat.mul_left_comm s 3,
      Nat.mul_add_mod_self_left]
    exact (A373443LiftBase.hex_congr (Nat.mod_modEq j 3)).symm
  · rintro ⟨x, hx⟩
    exact hn ⟨x.val, (((Nat.mod_modEq n 9).mul_left 8).add_right 1).symm.trans hx⟩

theorem main : H1 → H2 → OMA.R_oeis_a373443_R1_H2_R1.H1 := by
  intro h1 h2 n hn hD
  by_cases hsmall : n ≤ 1332329
  · exact hsmall
  obtain ⟨a, ha, hlo, hhi⟩ := dyadicBand (Nat.lt_of_not_ge hsmall)
  set s := 2^a
  have hscale : 2^(a+1) = 2*s := pow_succ' 2 a
  obtain ⟨k, hk, hmod⟩ :=
    A373443Lift.iterate_lift n 1 ⟨0, by decide, Nat.mod_one n⟩ (a+1)
  rw [mul_one, hscale] at hk hmod
  have hkpos : k*(2*k-1) < n := by
    nlinarith [A373443LiftBase.hex_add k, Nat.mul_self_lt_mul_self hk]
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hkpos.le).mp hmod.symm
  have hqeq : n = (2*s)*q+k*(2*k-1) := by omega
  have hq0 := Nat.pos_of_mul_pos_left (show 0 < (2*s)*q by omega)
  have hqu : q < 8*(2*s) := Nat.lt_of_mul_lt_mul_left (a := 2*s) (by nlinarith)
  have hqpr := notPractical hn hqeq
  have hsmall := @smallQuotient (a+1) q
  have heven := @evenQuotient (a+1)
  have hprime := @primeObstruction (a+1) q
  rw [hscale] at hsmall heven hprime
  have hql : 4*s < q := by
    by_contra! h
    exact hqpr (hsmall hq0 (by omega))
  have hqo : ¬ 2 ∣ q := fun he => hqpr (heven hq0 hqu he)
  have hqprime := hprime (by omega) (by omega) (by omega) hqo hqpr
  have hqu' : q ≤ 4*k+4*s-1 := by
    by_contra! h
    have heq : n = (2*s)*(q-(4*k+4*s-1))+(k+2*s)*(2*(k+2*s)-1) := by
      rw [shiftRemainder k (2*s) _ (by omega), show 2*(2*s) = 4*s by omega,
        Nat.sub_add_cancel h.le]
      exact hqeq
    apply notPractical hn heq
    exact heven (by omega) (by omega) (by omega)
  have second (j r : ℕ) (hj : k<s ∧ j=k+s ∨ j+s=k)
      (heq : n = s*r+j*(2*j-1)) (hl : 2*s < r) (hu : r < 30*s)
      (ho : ¬ 2 ∣ r) (hshort : k < s → r < 10*s) : n ≤ 1332329 := by
    rcases oddObstruction ha hl hu ho (notPractical hn heq) with hp | ⟨m, hm, hml⟩
    · exact h1 n a k j q r hn hD ha hk hlo hhi hqeq hqprime hql hqu' hj heq hp hl hu
    · rw [hm] at heq
      refine h2 n a k j q m hn (singularClasses hD heq) ha hk hlo hhi hqeq hqprime hql hqu'
        (hj.resolve_left ?_) heq hml (by omega) ?_
      · rintro ⟨hk, -⟩
        have := hshort hk
        omega
      · apply primeObstruction ha (by omega) (by omega) (by omega)
        intro hp
        change IsPractical (s*m) at hp
        have hsum : s*m ≤ ∑ d ∈ (s*m).divisors, d := Finset.single_le_sum
          (f := id) (by simp) ((s*m).mem_divisors_self hp.1.ne')
        have := Nat.le_mul_of_pos_right s (by omega : 0 < m)
        apply notPractical hn heq
        simpa only [Nat.mul_assoc, Nat.mul_comm m 3] using
          A373443Bridge.pracMul hp (by decide : 0 < 3) (by omega)
  by_cases h : k < s
  · let r := 2*q-(4*k+2*s-1)
    have hr : r+(4*k+2*s-1) = 2*q := Nat.sub_add_cancel (by omega)
    refine second (k+s) r (Or.inl ⟨h,rfl⟩) ?_ ?_ ?_ ?_ ?_ <;> try omega
    rw [shiftRemainder k s r (by omega), hr, ← Nat.mul_assoc, Nat.mul_comm s 2]
    exact hqeq
  · let j := k-s
    have hj : j+s = k := Nat.sub_add_cancel (by omega)
    let r := 2*q+(4*j+2*s-1)
    have hshift := shiftRemainder j s (2*q) (by omega)
    rw [hj, ← Nat.mul_assoc, Nat.mul_comm s 2] at hshift
    refine second j r (Or.inr hj) (hqeq.trans hshift) ?_ ?_ ?_ (by omega) <;> dsimp [r] <;> omega

end

end OMA.R_oeis_a373443_R1_H2_R1_H1_R1
