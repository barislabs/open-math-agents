import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2

/-!
Each quotient root has a lift of order dividing n, obtained by removing the
kernel part of the order of any lift. For a subgroup of order n in the quotient,
apply Schur–Zassenhaus to the kernel inside its preimage.

AI agents by Baris Ari
-/

open Subgroup QuotientGroup
open OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2 (card_preimage)

/-- Coprime kernel orders give both the root-count inequality and subgroup lifting. -/
theorem OMA.solution :
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.H1 := by
  intro G _ _ K _ n _ hc
  let q := mk' K
  refine ⟨?_, ?_⟩
  · let f : {x : G | x ^ n = 1} → {y : G ⧸ K | y ^ n = 1} :=
      fun x => ⟨q x, by
        change q x.val ^ n = 1
        rw [← map_pow, x.prop, map_one]⟩
    change Nat.card {y : G ⧸ K | y ^ n = 1} ≤ Nat.card {x : G | x ^ n = 1}
    apply Nat.card_le_card_of_surjective f
    intro y
    obtain ⟨x, hx⟩ := mk'_surjective K y.val
    change q x = y.val at hx
    have hxK : x ^ n ∈ K := (eq_one_iff _).mp (by
      change q (x ^ n) = 1
      rw [map_pow, hx]
      exact y.prop)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
      (hc.coprime_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr y.prop))
    have hroot : (x ^ Nat.card K) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp (K.orderOf_dvd_natCard hxK)
    refine ⟨⟨(x ^ Nat.card K) ^ m, ?_⟩, Subtype.ext ?_⟩
    · change ((x ^ Nat.card K) ^ m) ^ n = 1
      rw [← pow_mul, mul_comm m n, pow_mul, hroot, one_pow]
    · change q ((x ^ Nat.card K) ^ m) = y.val
      simpa only [map_pow, hx] using hm
  · intro J hJ
    let P := J.comap q
    let N := K.subgroupOf P
    let : N.Normal := inferInstanceAs (K.comap P.subtype).Normal
    have hKP : K ≤ P := fun x hx => by
      change q x ∈ J
      rw [show q x = 1 from (eq_one_iff x).mpr hx]
      exact J.one_mem
    have hN : Nat.card N = Nat.card K :=
      Nat.card_congr (subgroupOfEquivOfLe hKP).toEquiv
    have hP : Nat.card P = Nat.card K * n :=
      (card_preimage K (J : Set (G ⧸ K))).trans (congrArg (Nat.card K * ·) hJ)
    have hindex : N.index = n := by
      have h := N.card_mul_index
      rw [hN, hP] at h
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
    obtain ⟨C, hC⟩ := exists_left_complement'_of_coprime (N := N) (by rwa [hN, hindex])
    exact ⟨C.map P.subtype, (P.card_subtype C).trans (hC.index_eq_card.symm.trans hindex)⟩
