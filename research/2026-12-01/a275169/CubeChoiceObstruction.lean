import OMAReductions.R_oeis_a275169_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# A finite cube-choice obstruction for A275169

Credit goes to AI agents by Baris Ari.

Dirichlet's theorem supplies a different prime congruent to 5 modulo 8
for each allowed cube.
The Chinese remainder theorem makes each remainder congruent to its assigned
prime modulo the square of that prime. Adding a common multiple of the
moduli puts the target above the cutoff and all the cubes. Each remainder
then has valuation one at its assigned prime, which precludes a norm.
-/

namespace A275169

/-- There is a common residue class giving every cube its own inert prime. -/
private theorem cube_congruences (s : Finset ℕ) :
    ∃ m r : ℕ, ∃ p : ℕ → ℕ, 0 < m ∧ Set.InjOn p (↑s : Set ℕ) ∧
      ∀ x ∈ s, (p x).Prime ∧ p x % 8 = 5 ∧ (p x) ^ 2 ∣ m ∧
        r ≡ x ^ 3 + p x [MOD (p x) ^ 2] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, id, Nat.one_pos, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, r, p, hm, hp, hs⟩ := ih
    obtain ⟨q, hmq, hq, hq5⟩ :=
      Nat.forall_exists_prime_gt_and_modEq m (q := 8) (a := 5) (by decide) (by decide)
    change q % 8 = 5 at hq5
    have hqd : ¬q ∣ m := fun hd => (Nat.not_le_of_lt hmq) (Nat.le_of_dvd hm hd)
    have hco : m.Coprime (q ^ 2) := (hq.coprime_iff_not_dvd.mpr hqd).symm.pow_right 2
    obtain ⟨t, htm, htq⟩ := Nat.chineseRemainder hco r (a ^ 3 + q)
    have hlt (x : ℕ) (hx : x ∈ s) : p x < q := by
      have hd := (dvd_pow_self (p x) (by decide : (2 : ℕ) ≠ 0)).trans (hs x hx).2.2.1
      exact (Nat.le_of_dvd hm hd).trans_lt hmq
    let p' := Function.update p a q
    have hup (x : ℕ) (hx : x ∈ s) : p x = p' x :=
      (Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _).symm
    refine ⟨m * q ^ 2, t, p', Nat.mul_pos hm (pow_pos hq.pos _), ?_, ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert (show a ∉ (↑s : Set ℕ) from ha)]
      refine ⟨hp.congr (fun x hx => hup x hx), ?_⟩
      rintro ⟨x, hx, he⟩
      rw [← hup x hx] at he
      exact (hlt x hx).ne (he.trans (Function.update_self _ _ _))
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hx
      · subst x
        rw [show p' a = q from Function.update_self _ _ _]
        exact ⟨hq, hq5, dvd_mul_left _ _, htq⟩
      · obtain ⟨hpx, h5, hd, hr⟩ := hs x hx
        rw [← hup x hx]
        exact ⟨hpx, h5, hd.trans (dvd_mul_right m (q ^ 2)), (htm.of_dvd hd).trans hr⟩

/-- Every finite set of cube choices can be given distinct primes of valuation exactly one. -/
theorem finite_cube_choice_valuation_one (s : Finset ℕ) (cutoff : ℕ) :
    ∃ n > cutoff, ∃ p : ℕ → ℕ, Set.InjOn p (↑s : Set ℕ) ∧
      ∀ x ∈ s, x ^ 3 < n ∧ (p x).Prime ∧ p x % 8 = 5 ∧
        (n - x ^ 3).factorization (p x) = 1 := by
  obtain ⟨m, r, p, hm, hi, hs⟩ := cube_congruences s
  let b := max cutoff (s.sup (fun x => x ^ 3))
  let n := r + (b + 1) * m
  have hbn : b < n :=
    (Nat.lt_succ_self b).trans_le
      (Nat.le_add_left_of_le (Nat.le_mul_of_pos_right (b + 1) hm))
  have hnr : n ≡ r [MOD m] := by simp [n]
  refine ⟨n, (le_max_left _ _).trans_lt hbn, p, hi, fun x hx => ?_⟩
  have hxs := Finset.le_sup (f := fun t : ℕ => t ^ 3) hx
  have hxn := hxs.trans_lt ((le_max_right cutoff _).trans_lt hbn)
  obtain ⟨hp, h5, hd, hr⟩ := hs x hx
  have hres : n ≡ x ^ 3 + p x [MOD (p x) ^ 2] := (hnr.of_dvd hd).trans hr
  have hc : n - x ^ 3 ≡ p x [MOD (p x) ^ 2] := by
    simpa using hres.sub_right hxn.le (Nat.le_add_right (x ^ 3) (p x))
  have hd₁ : p x ∣ n - x ^ 3 :=
    Nat.modEq_zero_iff_dvd.mp ((hc.of_dvd (dvd_pow_self _ (by decide))).trans
      (Nat.modulus_modEq_zero))
  have hd₂ : ¬(p x) ^ 2 ∣ n - x ^ 3 := by
    intro h
    have h' := Nat.modEq_zero_iff_dvd.mp (hc.symm.trans h.modEq_zero_nat)
    exact (not_le_of_gt (lt_self_pow₀ hp.one_lt (by decide : 1 < 2)))
      (Nat.le_of_dvd hp.pos h')
  have hnz := Nat.sub_ne_zero_of_lt hxn
  have h₁ := (hp.dvd_iff_one_le_factorization hnz).mp hd₁
  have h₂ := mt (hp.pow_dvd_iff_le_factorization hnz).mpr hd₂
  exact ⟨hxn, hp, h5, by omega⟩

/-- Above any cutoff, some target defeats all cubes in the specified finite set. -/
theorem finite_cube_choice_obstruction (s : Finset ℕ) (cutoff : ℕ) :
    ∃ n > cutoff, ∀ x ∈ s, ¬ ∃ y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  obtain ⟨n, hn, p, -, hs⟩ := finite_cube_choice_valuation_one s cutoff
  refine ⟨n, hn, ?_⟩
  rintro x hx ⟨y, z, he⟩
  obtain ⟨-, hp, h5, hv⟩ := hs x hx
  have hnorm : n - x ^ 3 = 2 * y ^ 2 + z ^ 2 := by omega
  simpa [hv] using
    (OMA.R_oeis_a275169_R1_H2_R1.even_of_norm (p x) hp (Or.inl h5) _ ⟨y, z, hnorm⟩)

end A275169

#print axioms A275169.finite_cube_choice_valuation_one
#print axioms A275169.finite_cube_choice_obstruction
