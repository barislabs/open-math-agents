import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group

/-!
Hall divisibility in normal cosets. Brauer's finite-permutation argument shows
that translating a root by a subgroup it normalises preserves the root
condition when the subgroup order divides the exponent. For each subgroup H
of the kernel with order dividing the exponent, an orbit of core cosets
under H-conjugation contributes exactly |H| roots. Sylow's theorem supplies
all the prime-power divisors of the gcd.

See Zemlin (1954), section 3.8, theorem (V), and Brauer (1969),
On a Theorem of Frobenius, DOI 10.2307/2316779. The permutation proof
is also given by Brusynskaya, Klyachko and Vasil'ev (2019), section 1.

AI agents by Baris Ari
-/

namespace HallNormalCoset

open Subgroup QuotientGroup

/-- If an integer divides every fibre size, it divides the source size. -/
private theorem dvd_card_of_fibres {A B : Type*} [Finite A] [Fintype B] (f : A → B)
    {m : ℕ} (h : ∀ b : B, m ∣ Nat.card {a : A // f a = b}) : m ∣ Nat.card A := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  exact Finset.dvd_sum fun b _ => h b

/-- The size of the fixed set of the first positive power with a fixed point. -/
private theorem first_fixed_dvd_card {A : Type*} [Finite A] (f : Equiv.Perm A) {m : ℕ}
    (hm : 0 < m) (hmin : ∀ i, 0 < i → (∃ a : A, (f ^ i) a = a) → m ≤ i) :
    m ∣ Nat.card {a : A // (f ^ m) a = a} := by
  classical
  let B := {a : A // (f ^ m) a = a}
  let g : Equiv.Perm B := f.subtypePermOfFintype fun a ha => by
    change (f ^ m) a = a at ha
    rw [← Equiv.Perm.mul_apply, (Commute.refl f).pow_left m |>.eq, Equiv.Perm.mul_apply, ha]
  have hg (i : ℕ) (b : B) : ((g ^ i) b : A) = (f ^ i) b.val := by
    unfold g
    rw [Equiv.Perm.subtypePerm_pow]
    rfl
  by_cases hb : Nonempty B
  · let b : B := Classical.choice hb
    have hgm : g ^ m = 1 := by
      ext a
      exact (hg m a).trans a.prop
    have ho : orderOf g = m := le_antisymm
      (Nat.le_of_dvd hm (orderOf_dvd_iff_pow_eq_one.mpr hgm))
      (hmin _ (orderOf_pos g) ⟨b, by simpa [pow_orderOf_eq_one] using (hg (orderOf g) b).symm⟩)
    let P := zpowers g
    have hP : Nat.card P = m := (Nat.card_zpowers g).trans ho
    let Q := MulAction.orbitRel.Quotient P B
    let : Fintype Q := Fintype.ofFinite Q
    let q : B → Q := Quotient.mk''
    apply dvd_card_of_fibres q
    intro z
    change m ∣ Nat.card ({a : B | (Quotient.mk'' a : Q) = z} : Set B)
    rw [show ({a : B | (Quotient.mk'' a : Q) = z} : Set B) = MulAction.orbit P z.out from
      Set.ext fun a => by rw [← MulAction.orbitRel.Quotient.orbit_eq_orbit_out z Quotient.out_eq']
                          exact MulAction.orbitRel.Quotient.mem_orbit.symm]
    have hstab : MulAction.stabilizer P z.out = ⊥ := by
      apply eq_bot_iff.mpr
      intro p hp
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp
        (mem_zpowers_iff_mem_range_orderOf.mp p.prop)
      rw [Finset.mem_range, ho] at hi
      have hfix : (g ^ i) z.out = z.out := by
        rw [hpi]
        exact hp
      have hi0 : i = 0 := by
        by_contra h
        exact (not_le_of_gt hi) (hmin i (Nat.pos_of_ne_zero h)
          ⟨z.out.val, (hg i z.out).symm.trans (congrArg Subtype.val hfix)⟩)
      simpa [hi0] using hpi.symm
    have he := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup P z.out)
    rw [Nat.card_prod, hstab, card_bot, mul_one, hP] at he
    rw [he]
  · let : IsEmpty B := not_nonempty_iff.mp hb
    change m ∣ Nat.card B
    rw [Nat.card_of_isEmpty]
    exact dvd_zero m

/-- Brauer's lemma for a finite subgroup normalised by the chosen element. -/
theorem exists_conj_pow_card {G : Type*} [Group G] [Finite G] (U : Subgroup G) {x u : G}
    (hx : x ∈ normalizer U) (hu : u ∈ U) :
    ∃ a ∈ U, x ^ Nat.card U * a = a * (x * u) ^ Nat.card U := by
  classical
  let f₀ : Equiv.Perm G := (Equiv.mulLeft x⁻¹).trans (Equiv.mulRight (x * u))
  let f : Equiv.Perm U := f₀.subtypePermOfFintype fun a ha => by
    change x⁻¹ * a * (x * u) ∈ U
    rw [← mul_assoc]
    exact U.mul_mem ((mem_normalizer_iff''.mp hx a).mp ha) hu
  have hpow (i : ℕ) (a : U) : ((f ^ i) a : G) = (x ^ i)⁻¹ * a.val * (x * u) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change x⁻¹ * ((f ^ i) a : G) * (x * u) = _
      rw [ih, pow_succ x, pow_succ (x * u)]
      group
  have hfix (i : ℕ) (a : U) : (f ^ i) a = a ↔ x ^ i * a.val = a.val * (x * u) ^ i := by
    rw [Subtype.ext_iff, hpow, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]
  let P (i : ℕ) := 0 < i ∧ ∃ a : U, (f ^ i) a = a
  have hP : ∃ i, P i := ⟨orderOf f, orderOf_pos f, 1, by simp⟩
  let m := Nat.find hP
  obtain ⟨hm, a, ha⟩ : P m := Nat.find_spec hP
  let C := U ⊓ centralizer ({x ^ m} : Set G)
  let B := {b : U // (f ^ m) b = b}
  have hcard : Nat.card B = Nat.card C := by
    let e : C → B := fun c => ⟨⟨c.val * a.val, U.mul_mem c.prop.1 a.prop⟩,
      (hfix m _).mpr (by
        have hc := (mem_centralizer_iff.mp c.prop.2) (x ^ m) (Set.mem_singleton _)
        change x ^ m * (c.val * a.val) = c.val * a.val * (x * u) ^ m
        rw [← mul_assoc, hc, mul_assoc, (hfix m a).mp ha, mul_assoc])⟩
    apply Nat.card_congr (Equiv.ofBijective e ⟨?_, ?_⟩).symm
    · intro c d h
      apply Subtype.ext
      exact mul_right_cancel (congrArg (fun b : B => b.val.val) h)
    · intro b
      let c : G := b.val.val * a.val⁻¹
      have hc : c ∈ C := by
        refine ⟨U.mul_mem b.val.prop (U.inv_mem a.prop), mem_centralizer_iff.mpr ?_⟩
        intro t ht
        obtain rfl := Set.mem_singleton_iff.mp ht
        change x ^ m * (b.val.val * a.val⁻¹) = b.val.val * a.val⁻¹ * x ^ m
        rw [← mul_assoc, (hfix m b.val).mp b.prop]
        have eq := (hfix m a).mp ha
        calc
          _ = b.val.val * (a.val⁻¹ * (x ^ m * a.val)) * a.val⁻¹ := by rw [eq]; group
          _ = _ := by group
      exact ⟨⟨c, hc⟩, Subtype.ext (Subtype.ext (by dsimp [e, c]; group))⟩
  have hd : m ∣ Nat.card U := (first_fixed_dvd_card f hm
    (fun i hi he => Nat.find_min' hP (show P i from ⟨hi, he⟩))).trans
    (hcard.symm ▸ card_dvd_of_le (inf_le_left : C ≤ U))
  obtain ⟨k, hk⟩ := hd
  have hfix_mul : (f ^ (m * k)) a = a := by
    rw [pow_mul]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self ha k
  exact ⟨a.val, a.prop, (hfix _ a).mp (hk ▸ hfix_mul)⟩


section Core

variable {G : Type*} [Group G]

/-- The largest subgroup of H normalised by x. -/
private def coreAt (H : Subgroup G) (x : G) : Subgroup G :=
  ⨅ g : zpowers x, H.comap (MulAut.conj g.val).toMonoidHom

/-- Membership is preserved in H by every conjugation by a power of x. -/
private theorem mem_coreAt {H : Subgroup G} {x a : G} :
    a ∈ coreAt H x ↔ ∀ g ∈ zpowers x, g * a * g⁻¹ ∈ H := by
  simp only [coreAt, mem_iInf, mem_comap, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, MulAut.conj_apply, Subtype.forall]

/-- The core is contained in H. -/
private theorem coreAt_le (H : Subgroup G) (x : G) : coreAt H x ≤ H := by
  intro a ha
  simpa using (mem_coreAt.mp ha) 1 (one_mem _)

/-- Conjugation by x preserves its core, since it shifts the powers of x. -/
private theorem mem_normalizer_coreAt (H : Subgroup G) (x : G) :
    x ∈ normalizer (coreAt H x) := by
  apply mem_normalizer_iff.mpr
  intro a
  simp only [mem_coreAt]
  constructor
  · intro ha g hg
    simpa only [mul_inv_rev, mul_assoc] using ha (g * x) (mul_mem hg (mem_zpowers x))
  · intro ha g hg
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using
      ha (g * x⁻¹) (mul_mem hg (inv_mem (mem_zpowers x)))

/-- Any subgroup of H normalised by x is contained in the core. -/
private theorem le_coreAt {H D : Subgroup G} {x : G} (hD : D ≤ H) (hx : x ∈ normalizer D) :
    D ≤ coreAt H x := by
  intro a ha
  exact mem_coreAt.mpr fun g hg =>
    hD ((mem_normalizer_iff.mp (zpowers_le.mpr hx hg) a).mp ha)

/-- The left coset through x of its core. -/
private def block (H : Subgroup G) (x : G) : Set G :=
  (x * ·) '' (coreAt H x : Set G)

/-- Each element belongs to its own block. -/
private theorem self_mem_block (H : Subgroup G) (x : G) : x ∈ block H x :=
  ⟨1, one_mem _, mul_one _⟩

/-- Each point of a block determines the same core and the same left coset. -/
private theorem block_eq_of_mem {H : Subgroup G} {x b : G} (hb : b ∈ block H x) :
    block H b = block H x := by
  obtain ⟨s, hs, rfl⟩ := hb
  have hs' : s ∈ normalizer (coreAt H x) := le_normalizer hs
  have hle : coreAt H x ≤ coreAt H (x * s) :=
    le_coreAt (coreAt_le H x) (mul_mem (mem_normalizer_coreAt H x) hs')
  have he : coreAt H (x * s) = coreAt H x := by
    refine le_antisymm (le_coreAt (coreAt_le H (x * s)) ?_) hle
    let N := normalizer (coreAt H (x * s) : Set G)
    have hxs : x * s ∈ N := mem_normalizer_coreAt H (x * s)
    have hsn : s ∈ N := le_normalizer (hle hs)
    simpa only [mul_inv_cancel_right] using N.mul_mem hxs (N.inv_mem hsn)
  change ((x * s) * ·) '' (coreAt H (x * s) : Set G) = (x * ·) '' (coreAt H x : Set G)
  rw [he]
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨s * t, mul_mem hs ht, (mul_assoc _ _ _).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨s⁻¹ * t, mul_mem (inv_mem hs) ht, by group⟩

/-- Conjugation by H transports the core blocks. -/
private theorem block_conj {H : Subgroup G} {h : G} (hh : h ∈ H) (x : G) :
    ((MulAut.conj h) '' block H x) = block H (h * x * h⁻¹) := by
  let f := MulAut.conj h
  have monotone_core (g z : G) (hg : g ∈ H) :
      (coreAt H z).map (MulAut.conj g).toMonoidHom ≤ coreAt H (g * z * g⁻¹) := by
    let e := MulAut.conj g
    apply le_coreAt
    · exact (Subgroup.map_mono (coreAt_le H z)).trans
        (mem_normalizer_iff_map_conj_eq.mp (le_normalizer hg)).le
    · exact le_normalizer_map e.toMonoidHom
        ⟨z, mem_normalizer_coreAt H z, rfl⟩
  have he : (coreAt H x).map f.toMonoidHom = coreAt H (h * x * h⁻¹) := by
    apply le_antisymm (monotone_core h x hh)
    have hb := Subgroup.map_mono (f := f.toMonoidHom)
      (monotone_core h⁻¹ (h * x * h⁻¹) (H.inv_mem hh))
    rwa [Subgroup.map_map, show f.toMonoidHom.comp (MulAut.conj h⁻¹).toMonoidHom =
      MonoidHom.id G from by ext a; change h * (h⁻¹ * a * h⁻¹⁻¹) * h⁻¹ = a; group,
      Subgroup.map_id, show h⁻¹ * (h * x * h⁻¹) * h⁻¹⁻¹ = x by group] at hb
  rw [block, block, ← he, Subgroup.coe_map, Set.image_image, Set.image_image]
  exact Set.image_congr fun s _ => map_mul f x s

/-- An element of H conjugates x into its block exactly when it belongs to the core. -/
private theorem conj_mem_block_iff [Finite G] {H : Subgroup G} {h x : G} (hh : h ∈ H) :
    h * x * h⁻¹ ∈ block H x ↔ h ∈ coreAt H x := by
  let S := coreAt H x
  have hx : x ∈ normalizer S := mem_normalizer_coreAt H x
  constructor
  · rintro ⟨s, hs, hxs⟩
    let D := S ⊔ zpowers h
    have hD : D ≤ H := sup_le (coreAt_le H x) (zpowers_le.mpr hh)
    have hinv : x⁻¹ ∈ normalizer S := inv_mem hx
    let f := MulAut.conj x⁻¹
    have hmap : D.map f.toMonoidHom ≤ D := by
      rw [Subgroup.map_sup, show S.map f.toMonoidHom = S from
        mem_normalizer_iff_map_conj_eq.mp hinv, sup_le_iff]
      refine ⟨le_sup_left, ?_⟩
      rw [map_le_iff_le_comap, zpowers_le, mem_comap]
      have hf : f h = s * h := by
        change x⁻¹ * h * (x⁻¹)⁻¹ = s * h
        rw [inv_inv, show x⁻¹ * h * x = (x⁻¹ * (h * x * h⁻¹)) * h by group, ← hxs]
        group
      change f h ∈ D
      rw [hf]
      exact mul_mem ((le_sup_left : S ≤ D) hs) ((le_sup_right : zpowers h ≤ D) (mem_zpowers h))
    have he : D.map f.toMonoidHom = D :=
      eq_of_le_of_card_ge hmap (card_map_of_injective f.injective).ge
    have hnorm : x ∈ normalizer D := by
      have hx' : x⁻¹ ∈ normalizer (D : Set G) := mem_normalizer_iff_map_conj_eq.mpr he
      simpa only [inv_inv] using (normalizer (D : Set G)).inv_mem hx'
    exact le_coreAt hD hnorm ((le_sup_right : zpowers h ≤ D) (mem_zpowers h))
  · intro hs
    refine ⟨(x⁻¹ * h * x) * h⁻¹, mul_mem ((mem_normalizer_iff''.mp hx h).mp hs)
      (inv_mem hs), ?_⟩
    group

end Core

section Count

open scoped Pointwise

variable {G : Type*} [Group G] [Finite G]

/-- Translates by a normalised subgroup of order dividing n stay among the n-th roots. -/
private theorem mul_pow_eq_one {U : Subgroup G} {x s : G} {n : ℕ}
    (hU : Nat.card U ∣ n) (hnorm : x ∈ normalizer U) (hx : x ^ n = 1) (hs : s ∈ U) :
    (x * s) ^ n = 1 := by
  obtain ⟨a, _, ha⟩ := exists_conj_pow_card U hnorm hs
  obtain ⟨k, rfl⟩ := hU
  have he : (x * s) ^ Nat.card U = a⁻¹ * x ^ Nat.card U * a := by
    rw [mul_assoc, ha, inv_mul_cancel_left]
  rw [pow_mul, he, show a⁻¹ * x ^ Nat.card U * a = a⁻¹ * x ^ Nat.card U * (a⁻¹)⁻¹ by simp,
    conj_pow, ← pow_mul, hx, mul_one, mul_inv_cancel]

/-- Each subgroup of the kernel whose order divides n gives a divisor of the fibre size. -/
theorem card_subgroup_dvd_root_fibre (K : Subgroup G) [K.Normal] (H : Subgroup G)
    (hHK : H ≤ K) {n : ℕ} (hd : Nat.card H ∣ n) (y : G ⧸ K) :
    Nat.card H ∣ {x : G | x ^ n = 1 ∧ mk' K x = y}.ncard := by
  classical
  let R : Set G := {x | x ^ n = 1 ∧ mk' K x = y}
  let action : MulAction H (Set G) :=
    MulAction.compHom (Set G) (ConjAct.toConjAct.toMonoidHom.comp H.subtype)
  let : MulAction H (Set G) := action
  let : SMul H (Set G) := action.toSMul
  have smul_eq (h : H) (S : Set G) :
      h • S = (MulAut.conj h.val) '' S := by
    change ((ConjAct.toConjAct h.val • ·) '' S) = _
    exact Set.image_congr fun z _ => ConjAct.toConjAct_smul_eq_mulAut_conj _ z
  have smul_block (h : H) (x : G) :
      h • block H x = block H (h.val * x * h.val⁻¹) :=
    (smul_eq h _).trans (block_conj h.prop x)
  have root_block (x : R) {z : G} (hz : z ∈ block H x.val) : z ∈ R := by
    obtain ⟨s, hs, rfl⟩ := hz
    have hsK : mk' K s = 1 := (eq_one_iff s).mpr (hHK (coreAt_le H x.val hs))
    exact ⟨mul_pow_eq_one ((card_dvd_of_le (coreAt_le H x.val)).trans hd)
      (mem_normalizer_coreAt H x.val) x.prop.1 hs,
      by rw [map_mul, x.prop.2, hsK, mul_one]⟩
  have root_conj (x : R) (h : H) : h.val * x.val * h.val⁻¹ ∈ R := by
    have hk : mk' K h.val = 1 := (eq_one_iff h.val).mpr (hHK h.prop)
    exact ⟨by rw [conj_pow, x.prop.1, mul_one, mul_inv_cancel],
      by rw [map_mul, map_mul, map_inv, hk, x.prop.2, inv_one, one_mul, mul_one]⟩
  let Q := MulAction.orbitRel.Quotient H (Set G)
  let q : R → Q := fun x => Quotient.mk'' (block H x.val)
  let qr : R → Set.range q := fun x => ⟨q x, ⟨x, rfl⟩⟩
  let : Fintype (Set.range q) := Fintype.ofFinite _
  change Nat.card H ∣ R.ncard
  rw [← Nat.card_coe_set_eq]
  apply dvd_card_of_fibres qr
  rintro ⟨_, x, rfl⟩
  let O := MulAction.orbit H (block H x.val)
  let T := {z : R // q z = q x}
  have orbit_iff (z : R) : q z = q x ↔ block H z.val ∈ O := by
    change (Quotient.mk'' (block H z.val) : Q) = Quotient.mk'' (block H x.val) ↔ _
    exact Quotient.eq''.trans MulAction.orbitRel_apply
  have mem_orbit_block (S : O) {z : G} (hz : z ∈ S.val) :
      z ∈ R ∧ block H z = S.val := by
    obtain ⟨h, hh⟩ := S.prop
    have he : block H (h.val * x.val * h.val⁻¹) = S.val :=
      (smul_block h x.val).symm.trans hh
    let b : R := ⟨h.val * x.val * h.val⁻¹, root_conj x h⟩
    have hzb : z ∈ block H b.val := he.symm ▸ hz
    exact ⟨root_block b hzb, (block_eq_of_mem hzb).trans he⟩
  let f : T → Σ S : O, S.val := fun z =>
    ⟨⟨block H z.val.val, (orbit_iff z.val).mp z.prop⟩, ⟨z.val.val, self_mem_block H _⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun t : Σ S : O, S.val => t.2.val) h))
    · rintro ⟨S, z, hz⟩
      obtain ⟨hr, he⟩ := mem_orbit_block S hz
      let a : R := ⟨z, hr⟩
      have ha : q a = q x := (orbit_iff a).mpr (he.symm ▸ S.prop)
      refine ⟨⟨a, ha⟩, Sigma.ext (Subtype.ext he) ?_⟩
      exact (Subtype.heq_iff_coe_eq (fun t => by
        change t ∈ block H z ↔ t ∈ S.val
        rw [he])).mpr rfl
  have hT : Nat.card T = Nat.card H := by
    let S := coreAt H x.val
    let : Fintype O := Fintype.ofFinite O
    have hb : (block H x.val).ncard = Nat.card S := by
      rw [block, Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel h),
        ← Nat.card_coe_set_eq]
      rfl
    have hcard (b : O) : Nat.card b.val = Nat.card S := by
      obtain ⟨h, hh⟩ := b.prop
      change h • block H x.val = b.val at hh
      rw [Nat.card_coe_set_eq, ← hh, smul_eq,
        Set.ncard_image_of_injective _ (MulAut.conj h.val).injective, hb]
    have hstab : MulAction.stabilizer H (block H x.val) = S.subgroupOf H := by
      ext h
      refine ⟨fun hh => (conj_mem_block_iff h.prop).mp ?_, fun hh => ?_⟩
      · have he := (MulAction.mem_stabilizer_iff.mp hh)
        rw [smul_block] at he
        exact he ▸ self_mem_block H _
      · exact MulAction.mem_stabilizer_iff.mpr
          ((smul_block h x.val).trans (block_eq_of_mem ((conj_mem_block_iff h.prop).mpr hh)))
    have hs : Nat.card (MulAction.stabilizer H (block H x.val)) = Nat.card S := by
      rw [hstab]
      exact Nat.card_congr (subgroupOfEquivOfLe (coreAt_le H x.val)).toEquiv
    have ho := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H (block H x.val))
    rw [Nat.card_prod, hs] at ho
    rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card]
    exact ho
  have he : Nat.card {a : R // qr a = qr x} = Nat.card T :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)
  rw [he, hT]

/-- Hall's divisibility for the n-th roots of unity in each normal coset. -/
theorem gcd_dvd_root_fibre (K : Subgroup G) [K.Normal] (n : ℕ) (y : G ⧸ K) :
    n.gcd (Nat.card K) ∣ {x : G | x ^ n = 1 ∧ mk' K x = y}.ncard := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp ha
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime p (ha.trans (Nat.gcd_dvd_right _ _))
  let H := P.map K.subtype
  have hH : Nat.card H = p ^ a := (K.card_subtype P).trans hP
  rw [← hH]
  exact card_subgroup_dvd_root_fibre K H (fun _ ⟨z, _, hz⟩ => hz ▸ z.prop)
    (hH ▸ ha.trans (Nat.gcd_dvd_left _ _)) y

/-- Every occupied fibre contains at least the gcd of the exponent and kernel order. -/
theorem root_fibre_lower_bound (K : Subgroup G) [K.Normal] (n : ℕ) (y : G ⧸ K)
    (h : {x : G | x ^ n = 1 ∧ mk' K x = y}.Nonempty) :
    n.gcd (Nat.card K) ≤ {x : G | x ^ n = 1 ∧ mk' K x = y}.ncard :=
  Nat.le_of_dvd h.ncard_pos (gcd_dvd_root_fibre K n y)

end Count
end HallNormalCoset

#print axioms HallNormalCoset.exists_conj_pow_card
#print axioms HallNormalCoset.card_subgroup_dvd_root_fibre
#print axioms HallNormalCoset.gcd_dvd_root_fibre
#print axioms HallNormalCoset.root_fibre_lower_bound
