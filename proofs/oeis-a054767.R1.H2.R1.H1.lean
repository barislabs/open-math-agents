import OMAReductions.R_oeis_a054767_R1_H2_R1

-- Credit: @barislabs
-- AI agents by Baris Ari

/-!
# Every Bell period annihilates the shift modulo the Touchard polynomial

The Bell functional sends `X ^ n` to the `n`th Bell residue. The binomial recurrence turns
translation by one into multiplication by `X`. Iterating proves the Touchard recurrence and
shows that the Bell annihilator is stable under translation. Its generator is therefore fixed
by translation and evaluates to a constant on the prime field. Since the ideal is proper, the
generator has positive degree, so the root bound forces its degree to be at least `p`.
The Touchard polynomial has degree `p` and lies in the ideal, so it generates the ideal.

Sources: OEIS A054767 (https://oeis.org/A054767) and Lunnon, Pleasants and Stephens,
Acta Arith. 35 (1979), §4 (https://doi.org/10.4064/aa-35-1-1-16). The Touchard argument
follows the umbral method in the sibling proof `oeis-a054767.R1.H1`. The target is from
the reduction by @brentglasgow.
For the relationship with the root order, see Gallardo, Appl. Math. E-Notes 16 (2016), §1.
-/
namespace BellPeriodAnnihilator

open Polynomial Finset

variable {p : ℕ}

/-- The linear functional sending each monomial X^n to the corresponding Bell residue. -/
private noncomputable def bellValue (p : ℕ) : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
  lsum (fun n => LinearMap.id.smulRight (Nat.bell n : ZMod p))

/-- The Bell value of a pure power is its indexed Bell residue. -/
@[simp] private lemma bellValue_X_pow (n : ℕ) : bellValue p (X ^ n) = (Nat.bell n : ZMod p) := by
  simp [X_pow_eq_monomial, bellValue, lsum_apply]

/-- The binomial Bell recurrence identifies translation with multiplication by X. -/
private lemma bellValue_translate (f : (ZMod p)[X]) :
    bellValue p (taylor 1 f) = bellValue p (X * f) := by
  suffices h : (bellValue p).comp (taylor 1) =
      (bellValue p).comp (LinearMap.mul (ZMod p) _ X) from LinearMap.congr_fun h f
  ext n
  change bellValue p (taylor 1 (monomial n 1)) = bellValue p (X * monomial n 1)
  rw [← X_pow_eq_monomial, taylor_X_pow, C_1, ← pow_succ', bellValue_X_pow, add_comm X 1,
    (Commute.one_left X).add_pow', map_sum]
  simp only [one_pow, one_mul, map_nsmul, bellValue_X_pow]
  simp [Nat.bell_succ', nsmul_eq_mul]

/-- Iterating translation produces the falling factorial in the Bell functional. -/
private lemma bellValue_falling (k : ℕ) (f : (ZMod p)[X]) :
    bellValue p ((∏ j ∈ range k, (X - C (j : ZMod p))) * f) =
      bellValue p (taylor (k : ZMod p) f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_assoc, ih, taylor_mul, map_sub, taylor_X, taylor_C,
      add_sub_cancel_right, ← bellValue_translate, taylor_taylor, Nat.cast_succ, add_comm]

/-- The leading term of X^p survives subtraction of X over the prime field. -/
private lemma prime_degree [Fact p.Prime] : IsMonicOfDegree (X ^ p - X : (ZMod p)[X]) p :=
  (isMonicOfDegree_X_pow _ p).sub (by simpa using (Fact.out : p.Prime).one_lt)

/-- The falling factorial over the prime field is the polynomial X^p - X. -/
private lemma falling_prime [Fact p.Prime] :
    ∏ j ∈ range p, (X - C (j : ZMod p)) = X ^ p - X := by
  have hprod : ∏ j ∈ range p, (X - C (j : ZMod p)) = ∏ a : ZMod p, (X - C a) := by
    refine prod_nbij' (fun j => (j : ZMod p)) (fun a => a.val)
      (fun _ _ => mem_univ _) (fun a _ => mem_range.mpr (ZMod.val_lt a))
      (fun j hj => ZMod.val_natCast_of_lt (mem_range.mp hj))
      (fun a _ => ZMod.natCast_zmod_val a) (fun _ _ => rfl)
  rw [hprod]
  change (Finset.univ.val.map (fun a : ZMod p => X - C a)).prod = _
  have hs := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hs
  rw [← hs]
  apply prod_multiset_X_sub_C_of_monic_of_roots_card_eq prime_degree.monic
  rw [hs, prime_degree.natDegree_eq]
  simp [ZMod.card]

/-- Touchard's polynomial annihilates all products in the Bell functional. -/
private lemma bellValue_touchard [Fact p.Prime] (f : (ZMod p)[X]) :
    bellValue p ((X ^ p - X - 1) * f) = 0 := by
  have h := bellValue_falling p f
  rw [falling_prime, ZMod.natCast_self, taylor_zero] at h
  rw [sub_mul, one_mul, map_sub, h, sub_self]

/-- A polynomial lies in the Bell annihilator when all its products have Bell value zero. -/
private def bellIdeal (p : ℕ) : Ideal ((ZMod p)[X]) where
  carrier := {f | ∀ g, bellValue p (f * g) = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg h := by rw [add_mul, map_add, hf h, hg h, add_zero]
  smul_mem' r f hf g := by
    simpa only [smul_eq_mul, mul_assoc, mul_left_comm r f] using hf (r * g)

/-- Translating an annihilator by one gives another annihilator. -/
private lemma bellIdeal_translate {f : (ZMod p)[X]} (hf : f ∈ bellIdeal p) :
    taylor 1 f ∈ bellIdeal p := by
  intro g
  obtain ⟨g, rfl⟩ := (taylorEquiv (1 : ZMod p)).surjective g
  change bellValue p (taylor 1 f * taylor 1 g) = 0
  rw [← taylor_mul, bellValue_translate, mul_left_comm]
  exact hf _

/-- Periodicity on monomials puts the period polynomial in the Bell annihilator. -/
private lemma period_mem_bellIdeal (m : ℕ)
    (hm : ∀ n : ℕ, (n + m).bell % p = n.bell % p) :
    X ^ m - 1 ∈ bellIdeal p := by
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, hf, hg, add_zero]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul,
      sub_mul, one_mul, ← pow_add, map_sub, bellValue_X_pow, bellValue_X_pow, add_comm m n,
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hm n), sub_self, smul_zero]

/-- The Touchard polynomial generates the Bell annihilator over the prime field. -/
private lemma touchard_dvd_of_bellIdeal [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f ∈ bellIdeal p) : X ^ p - X - 1 ∣ f := by
  have hp : p.Prime := Fact.out
  let T : (ZMod p)[X] := X ^ p - X - 1
  have hT : T ∈ bellIdeal p := bellValue_touchard
  have hdegree : IsMonicOfDegree T p := prime_degree.sub (by simpa using hp.pos)
  let q := Submodule.IsPrincipal.generator (bellIdeal p)
  have hq : q ∈ bellIdeal p := Submodule.IsPrincipal.generator_mem _
  have hdvd {g : (ZMod p)[X]} (hg : g ∈ bellIdeal p) : q ∣ g :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp hg
  have hproper : ¬ IsUnit q := by
    intro hu
    obtain ⟨r, hr⟩ := isUnit_iff_dvd_one.mp hu
    have hone : bellValue p 1 = 1 := by simpa using (bellValue_X_pow (p := p) 0)
    exact one_ne_zero (hone.symm.trans (hr ▸ hq r))
  have hfixed : q = taylor 1 q :=
    eq_of_dvd_of_natDegree_le_of_leadingCoeff (hdvd (bellIdeal_translate hq)) (by simp) (by simp)
  have hperiod : Function.Periodic (fun x => q.eval x) 1 := fun x =>
    (taylor_eval 1 q x).symm.trans (congrArg (eval x) hfixed.symm)
  have heval (x : ZMod p) : q.eval x = q.eval 0 := by
    simpa using hperiod.nat_mul_eq x.val
  have hdegq : p ≤ q.natDegree := by
    simpa [heval, ZMod.card, Finset.image_const Finset.univ_nonempty] using
      FiniteField.card_image_polynomial_eval
      (degree_pos_of_not_isUnit_of_dvd_monic hdegree.monic hproper (hdvd hT))
  have hqT := associated_of_dvd_of_natDegree_le (hdvd hT) hdegree.monic.ne_zero
    (hdegree.natDegree_eq.trans_le hdegq)
  exact hqT.dvd'.trans (hdvd hf)

end BellPeriodAnnihilator

theorem OMA.solution : OMA.R_oeis_a054767_R1_H2_R1.H1 := by
  intro p hp m hm
  have : Fact p.Prime := ⟨hp⟩
  exact BellPeriodAnnihilator.touchard_dvd_of_bellIdeal
    (BellPeriodAnnihilator.period_mem_bellIdeal m hm.2)
