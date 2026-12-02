import H2AnchorBound

/-! A centre which can move many anchors to other anchors along its rays
is too costly in anchor-pair incidences to account for quadratic line count.
Research by AI agents by Baris Ari, for the R3 reduction by @ubuwaits. -/

namespace H2AnchorTransport

open EuclideanGeometry
open scoped Classical

noncomputable def secantsAt (B : Finset ℝ²) (p : ℝ²) : Finset (Finset ℝ²) :=
  (B.powersetCard 2).filter fun e => p ∈ affineSpan ℝ (e : Set ℝ²)

/-- Every moved anchor uses an unordered anchor pair through the centre.
Only its two endpoints can charge the same pair. -/
theorem moved_card_le (B U : Finset ℝ²) (p : ℝ²) (f : ℝ² → ℝ²) (hU : U ⊆ B)
    (moves : ∀ a ∈ U, f a ∈ B ∧ f a ≠ a ∧ p ∈ line[ℝ,a,f a]) :
    U.card ≤ 2 * (secantsAt B p).card := by
  classical
  let key (a : ℝ²) : Finset ℝ² := {a, f a}
  have belongs (a) (ha : a ∈ U) : key a ∈ secantsAt B p := by
    obtain ⟨hf, hne, hon⟩ := moves a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨hU ha, Finset.singleton_subset_iff.mpr hf⟩
    · simp [key, hne.symm]
    · simpa [key] using hon
  have fibre (e) (he : e ∈ secantsAt B p) : (U.filter fun a => key a = e).card ≤ 2 := by
    have hec := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    calc
      _ ≤ e.card := by
        apply Finset.card_le_card
        intro a ha
        rw [← (Finset.mem_filter.mp ha).2]
        simp [key]
      _ = 2 := hec
  calc
    U.card = ∑ e ∈ secantsAt B p, (U.filter fun a => key a = e).card :=
      Finset.card_eq_sum_card_fiberwise belongs
    _ ≤ ∑ _e ∈ secantsAt B p, 2 := Finset.sum_le_sum fibre
    _ = _ := by simp [mul_comm]

/-- At a centre incident with only two anchor pairs, at most four anchors
can be moved along its rays to other anchors. -/
theorem two_secants_transport_at_most_four (B U : Finset ℝ²) (p : ℝ²) (f : ℝ² → ℝ²)
    (hU : U ⊆ B) (moves : ∀ a ∈ U, f a ∈ B ∧ f a ≠ a ∧ p ∈ line[ℝ,a,f a])
    (two : (secantsAt B p).card ≤ 2) : U.card ≤ 4 := by
  have h := moved_card_le B U p f hU moves
  omega

/-- Any anchor pair accounts for at most two centres in a cap-four drawing. -/
theorem total_load_count (T B P : Finset ℝ²) (sub : B ⊆ T) (hP : P ⊆ T \ B)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) :
    (∑ p ∈ P, (secantsAt B p).card) ≤ 2 * B.card.choose 2 := by
  classical
  let incident (p : ℝ²) (e : Finset ℝ²) := p ∈ affineSpan ℝ (e : Set ℝ²)
  have right (e) (he : e ∈ B.powersetCard 2) : (P.bipartiteBelow incident e).card ≤ 2 := by
    obtain ⟨hB, hc⟩ := Finset.mem_powersetCard.mp he
    let onLine := P.bipartiteBelow incident e
    have apart : Disjoint onLine e := by
      apply Finset.disjoint_left.mpr
      intro q hq hqe
      exact (Finset.mem_sdiff.mp (hP (Finset.mem_filter.mp hq).1)).2 (hB hqe)
    have hfour : (onLine ∪ e).card ≤ 4 := by
      by_contra! h
      obtain ⟨S, hS, hsize⟩ := Finset.exists_subset_card_eq (show 5 ≤ (onLine ∪ e).card by omega)
      refine cap (S : Set ℝ²) ?_ S.finite_toSet (by simpa using hsize) ?_
      · apply Finset.coe_subset.mpr
        intro q hq
        rcases Finset.mem_union.mp (hS hq) with hq | hq
        · exact (Finset.mem_sdiff.mp (hP (Finset.mem_filter.mp hq).1)).1
        · exact sub (hB hq)
      · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
        apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
        refine ⟨a, b -ᵥ a, ?_⟩
        intro q hq
        have hon : q ∈ line[ℝ,a,b] := by
          rcases Finset.mem_union.mp (hS hq) with hq | hq
          · simpa [incident] using (Finset.mem_filter.mp hq).2
          · exact subset_affineSpan ℝ _ (by simpa using hq)
        obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hon
        exact ⟨u, hu.symm⟩
    rw [Finset.card_union_of_disjoint apart, hc] at hfour
    change onLine.card ≤ 2
    omega
  calc
    _ = ∑ p ∈ P, ((B.powersetCard 2).bipartiteAbove incident p).card := rfl
    _ = ∑ e ∈ B.powersetCard 2, (P.bipartiteBelow incident e).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow incident
    _ ≤ ∑ _e ∈ B.powersetCard 2, 2 := Finset.sum_le_sum right
    _ = _ := by simp [mul_comm]

theorem load_count (T B P : Finset ℝ²) (sub : B ⊆ T) (hP : P ⊆ T \ B)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (r : ℕ)
    (load : ∀ p ∈ P, r ≤ (secantsAt B p).card) :
    r * P.card ≤ 2 * B.card.choose 2 := by
  calc
    _ = ∑ _p ∈ P, r := by simp [mul_comm]
    _ ≤ ∑ p ∈ P, (secantsAt B p).card := Finset.sum_le_sum load
    _ ≤ _ := total_load_count T B P sub hP cap

/-- Generation supplies two distinct unordered pairs at every non-anchor. -/
theorem two_incident_of_generated (T B : Finset ℝ²) (gen : H2Check.Generated T B)
    (p : ℝ²) (hp : p ∈ T \ B) : 2 ≤ (secantsAt B p).card := by
  classical
  obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, diff, h₁, h₂⟩ := (gen p hpT).resolve_left hpB
  have entry (x y : ℝ²) (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y)
      (hon : p ∈ line[ℝ,x,y]) : ({x,y} : Finset ℝ²) ∈ secantsAt B p := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, by simp [hne]⟩, by simpa using hon⟩
    exact Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
  refine Finset.one_lt_card.mpr ⟨_, entry a b ha hb hab h₁, _, entry c d hc hd hcd h₂, ?_⟩
  intro eq
  exact diff (by simpa using congrArg (fun e : Finset ℝ² => affineSpan ℝ (e : Set ℝ²)) eq)

/-- The unused anchor-pair slots and extra witnesses together have total
size at most the number of anchors at the endpoint budget. -/
theorem endpoint_slot_defect (T B : Finset ℝ²) (sub : B ⊆ T)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (gen : H2Check.Generated T B)
    (cheap : B.card^2 ≤ 2 * T.card) :
    let total := ∑ p ∈ T \ B, (secantsAt B p).card
    (2 * B.card.choose 2 - total) + ∑ p ∈ T \ B, ((secantsAt B p).card - 2) ≤ B.card := by
  classical
  let total := ∑ p ∈ T \ B, (secantsAt B p).card
  let excess := ∑ p ∈ T \ B, ((secantsAt B p).card - 2)
  change 2 * B.card.choose 2 - total + excess ≤ B.card
  have htotal : total ≤ 2 * B.card.choose 2 := total_load_count T B (T \ B) sub (fun _ h => h) cap
  have hexcess : excess + 2 * (T \ B).card = total := calc
    _ = ∑ p ∈ T \ B, ((secantsAt B p).card - 2 + 2) := by
      simp [Finset.sum_add_distrib, excess, mul_comm]
    _ = _ := Finset.sum_congr rfl (fun p hp => Nat.sub_add_cancel (two_incident_of_generated T B gen p hp))
  have hslots : 2 * B.card.choose 2 + B.card = B.card^2 := by
    rw [mul_comm 2, Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self _)]
    cases B.card <;> simp [pow_two, Nat.mul_succ]
  have hsize := Finset.card_sdiff_add_card_eq_card sub
  omega

/-- At most `B.card` non-anchors use more than two anchor pairs. -/
theorem endpoint_exception_count (T B : Finset ℝ²) (sub : B ⊆ T)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (gen : H2Check.Generated T B)
    (cheap : B.card^2 ≤ 2 * T.card) :
    ((T \ B).filter fun p => 2 < (secantsAt B p).card).card ≤ B.card := by
  classical
  let exceptional := (T \ B).filter fun p => 2 < (secantsAt B p).card
  change exceptional.card ≤ B.card
  have hsum : exceptional.card ≤ ∑ p ∈ T \ B, ((secantsAt B p).card - 2) := calc
    _ = ∑ _p ∈ exceptional, 1 := by simp
    _ ≤ ∑ p ∈ exceptional, ((secantsAt B p).card - 2) := by
      apply Finset.sum_le_sum
      intro p hp
      have h := (Finset.mem_filter.mp hp).2
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact hsum.trans ((Nat.le_add_left _ _).trans (endpoint_slot_defect T B sub cap gen cheap))

/-- Lines through centres which each move `r` or more anchors are sparse
under the H2 anchor budget as `r` grows. -/
theorem lines_through_transport_centres (T B P : Finset ℝ²)
    (sub : B ⊆ T) (hP : P ⊆ T \ B) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (r : ℕ) (transport : ∀ p ∈ P, ∃ U ⊆ B, r ≤ U.card ∧ ∃ f : ℝ² → ℝ²,
      ∀ a ∈ U, f a ∈ B ∧ f a ≠ a ∧ p ∈ line[ℝ,a,f a]) :
    r * ({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | ∃ p ∈ P, p ∈ L}).ncard ≤
      4 * B.card.choose 2 * T.card := by
  classical
  have loads (p) (hp : p ∈ P) : r / 2 + r % 2 ≤ (secantsAt B p).card := by
    obtain ⟨U, hU, hsize, f, hf⟩ := transport p hp
    have h := hsize.trans (moved_card_le B U p f hU hf)
    omega
  have hPcount := load_count T B P sub hP cap (r / 2 + r % 2) loads
  have hscale : r * P.card ≤ 4 * B.card.choose 2 := by
    have hr : r ≤ 2 * (r / 2 + r % 2) := by omega
    calc
      r * P.card ≤ (2 * (r / 2 + r % 2)) * P.card := Nat.mul_le_mul_right _ hr
      _ = 2 * ((r / 2 + r % 2) * P.card) := by ring
      _ ≤ 2 * (2 * B.card.choose 2) := Nat.mul_le_mul_left 2 hPcount
      _ = 4 * B.card.choose 2 := by ring
  calc
    _ ≤ r * (P.card * T.card) := Nat.mul_le_mul_left _ (H2Check.lines_meeting_anchors T P)
    _ = (r * P.card) * T.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hscale

#print axioms moved_card_le
#print axioms two_secants_transport_at_most_four
#print axioms total_load_count
#print axioms load_count
#print axioms two_incident_of_generated
#print axioms endpoint_slot_defect
#print axioms endpoint_exception_count
#print axioms lines_through_transport_centres

end H2AnchorTransport
