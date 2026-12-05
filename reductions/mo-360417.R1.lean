import OMAStatements.S_mo_360417

/-!
For exactly two nonreal roots, complex conjugation supplies a transposition. Otherwise,
H1 asks for a separable reduction with one quadratic factor and all other factor degrees
odd. H2 is Dedekind's factorisation theorem. Some Galois element then has those cycle
lengths, and raising it to the product of the remaining cycle lengths leaves a transposition.
Irreducibility in prime degree now forces the full symmetric group.

Source: https://mathoverflow.net/questions/360417
Frobenius lifting reference: https://www.jmilne.org/math/CourseNotes/ANT301.pdf, Theorem 8.23.
Credit: AI agents by Baris Ari (@barislabs).
-/

namespace OMA.R_mo_360417_R1

open Polynomial Equiv
open OMA.S_mo_360417 (Special)

/-- Outside the complex-conjugation case, a good prime has one quadratic and odd degrees. -/
def H1 : Prop :=
  ∀ (p : ℕ) (f : ℤ[X]), p.Prime → 5 ≤ p → Special f → f.natDegree = p →
    (let g := f.map (Int.castRingHom ℚ)
     Fintype.card (g.rootSet ℂ) ≠ Fintype.card (g.rootSet ℝ) + 2) →
    ∃ (q : ℕ) (_ : Fact q.Prime) (factors : Multiset ((ZMod q)[X]))
      (oddDegrees : Multiset ℕ),
      (f.map (Int.castRingHom (ZMod q))).Separable ∧
      factors.prod = f.map (Int.castRingHom (ZMod q)) ∧
      (∀ a ∈ factors, a.Monic ∧ Irreducible a) ∧
      factors.map natDegree = 2 ::ₘ oddDegrees ∧ ∀ d ∈ oddDegrees, Odd d

/-- Frobenius on the roots lifts the factor degrees of any good prime, omitting fixed points. -/
def H2 : Prop := by
  classical
  exact ∀ (f : ℤ[X]), f.Monic → ∀ (q : ℕ) [Fact q.Prime]
      (factors : Multiset ((ZMod q)[X])),
    (f.map (Int.castRingHom (ZMod q))).Separable →
    factors.prod = f.map (Int.castRingHom (ZMod q)) →
    (∀ a ∈ factors, a.Monic ∧ Irreducible a) →
    let g := f.map (Int.castRingHom ℚ)
    letI := Gal.splits_ℚ_ℂ (p := g)
    ∃ σ : g.Gal, (Gal.galActionHom g ℂ σ).cycleType =
      (factors.map natDegree).filter (1 < ·)

/-- An odd product of all remaining cycle lengths kills them while preserving the swap. -/
lemma pow_isSwap {A : Type*} [Fintype A] [DecidableEq A] (σ : Perm A)
    (m : Multiset ℕ) (ht : σ.cycleType = 2 ::ₘ m) (hm : ∀ d ∈ m, Odd d) :
    (σ ^ m.prod).IsSwap := by
  have hodd : Odd m.prod := Multiset.prod_induction Odd m (fun _ _ => Odd.mul) odd_one hm
  obtain ⟨c, r, rfl, hdis, hc, hlen⟩ :=
    Perm.mem_cycleType_iff.mp (show 2 ∈ σ.cycleType by simp [ht])
  have hswap := Perm.card_support_eq_two.mp hlen
  have hr : r.cycleType = m := by
    simpa [hdis.cycleType_mul, hc.cycleType, hlen] using ht
  have hkill : r ^ m.prod = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType, hr, Multiset.lcm_dvd]
    exact fun d hd => Multiset.dvd_prod hd
  rwa [hdis.commute.mul_pow, hkill, mul_one, ← pow_mod_orderOf c, hswap.orderOf,
    Nat.odd_iff.mp hodd, pow_one]

/-- A swap in the prime-degree faithful root action makes the action surjective. -/
lemma bijective_of_swap {g : ℚ[X]} [Fact (g.map (algebraMap ℚ ℂ)).Splits]
    (hirr : Irreducible g) (hp : g.natDegree.Prime)
    {τ : Perm (g.rootSet ℂ)} (hτ : τ ∈ (Gal.galActionHom g ℂ).range)
    (hs : τ.IsSwap) : Function.Bijective (Gal.galActionHom g ℂ) := by
  classical
  have hcard : Fintype.card (g.rootSet ℂ) = g.natDegree :=
    card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _)
  have hinj := Gal.galActionHom_injective g ℂ
  refine ⟨hinj, MonoidHom.range_eq_top.mp (Perm.subgroup_eq_top_of_swap_mem ?_ ?_ hτ hs)⟩
  · rwa [hcard]
  · rw [hcard, Fintype.card_eq_nat_card,
      Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm]
    exact Gal.prime_degree_dvd_card hirr hp

/-- Transport the faithful action along an enumeration of all complex roots. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_360417.main := by
  classical
  intro h1 h2 p hp hp5 f hf hfp
  let g := f.map (Int.castRingHom ℚ)
  let := Gal.splits_ℚ_ℂ (p := g)
  have hirr : Irreducible g :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.1.isPrimitive).mp hf.2.1
  have hdegree : g.natDegree = p := (hf.1.natDegree_map _).trans hfp
  have hprime : g.natDegree.Prime := hdegree ▸ hp
  have hcard : Fintype.card (g.rootSet ℂ) = p :=
    (card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits (g.map _))).trans hdegree
  have hbij : Function.Bijective (Gal.galActionHom g ℂ) := by
    by_cases hreal : Fintype.card (g.rootSet ℂ) = Fintype.card (g.rootSet ℝ) + 2
    · exact Gal.galActionHom_bijective_of_prime_degree hirr hprime hreal
    · obtain ⟨q, hq, factors, m, hsep, hprod, hfac, hdeg, hodd⟩ := h1 p f hp hp5 hf hfp hreal
      let : Fact q.Prime := hq
      obtain ⟨σ, hσ⟩ := h2 f hf.1 q factors hsep hprod hfac
      rw [hdeg, Multiset.filter_cons_of_pos _ (by decide : 1 < 2)] at hσ
      exact bijective_of_swap hirr hprime ⟨σ ^ _, map_pow _ _ _⟩
        (pow_isSwap _ _ hσ fun d hd => hodd d (Multiset.mem_filter.mp hd).1)
  exact ⟨(MulEquiv.ofBijective (Gal.galActionHom g ℂ) hbij).trans
    (Fintype.equivFinOfCardEq hcard).permCongrHom⟩

end OMA.R_mo_360417_R1
