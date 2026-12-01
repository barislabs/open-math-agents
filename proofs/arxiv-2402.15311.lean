import OMAStatements.S_arxiv_2402_15311

-- Problem arxiv-2402.15311 (Lemma 3.2 of Cirelli, Groisman, Huang and Vivas)
-- Credit: @barislabs
-- Proof sketch: put w = u - v and let τ be the first time some coordinate of w is negative.
-- At τ every coordinate is nonnegative and one of them, say w_i, is zero, with negative values
-- of w_i arbitrarily soon after τ. The strict inequality and the nonnegative weights make the
-- derivative of w_i at τ positive, so w_i is positive just after τ: a contradiction.

open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, ht₀, i₀, hi₀⟩ := hcon
  -- `w = u - v`; `S` is the set of times at which some coordinate of `w` is negative.
  set w : ℝ → V → ℝ := fun t i => u t i - v t i with hw
  have hwd (t : ℝ) (ht : 0 ≤ t) (i : V) :
      HasDerivWithinAt (fun s => w s i) (du t i - dv t i) (Ici 0) t := (hu t ht i).sub (hv t ht i)
  set S := {t : ℝ | 0 ≤ t ∧ ∃ i, w t i < 0}
  have hne : S.Nonempty := ⟨t₀, ht₀, i₀, sub_neg.2 hi₀⟩
  have hS : BddBelow S := ⟨0, fun t ht => ht.1⟩
  set τ := sInf S
  have hτ : 0 ≤ τ := le_csInf hne fun t ht => ht.1
  -- Before `τ` and at `τ`, every coordinate of `w` is nonnegative.
  have hbefore (t : ℝ) (ht : 0 ≤ t) (htτ : t < τ) (i : V) : 0 ≤ w t i :=
    not_lt.1 fun h => (csInf_le hS ⟨ht, i, h⟩).not_gt htτ
  have hat (i : V) : 0 ≤ w τ i := by
    rcases hτ.eq_or_lt with h | h
    · rw [← h]; exact sub_nonneg.2 (h0 i)
    · have hc := ((hwd τ hτ i).continuousWithinAt.mono
        fun t (ht : t ∈ Ico 0 τ) => ht.1).tendsto
      rw [nhdsWithin_Ico_eq_nhdsLT h] at hc
      exact ge_of_tendsto hc (eventually_of_mem (Ioo_mem_nhdsLT h) fun t ht =>
        hbefore t ht.1.le ht.2 i)
  -- Some coordinate is negative at times arbitrarily close to `τ` from the right.
  have hfreq : ∃ᶠ t in 𝓝[>] τ, ∃ i, w t i < 0 := by
    intro hev
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    refine (le_csInf hne fun t ht => ?_).not_gt hb
    by_contra hlt
    obtain ⟨i, hi⟩ := ht.2
    rcases (csInf_le hS ht).eq_or_lt with h | h
    · rw [← h] at hi; exact (hat i).not_gt hi
    · exact hsub ⟨h, not_le.1 hlt⟩ ⟨i, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ t in 𝓝[>] τ, w t i < 0 := by
    by_contra h
    push Not at h
    exact hfreq (eventually_all.2 h |>.mono fun t ht ⟨j, hj⟩ => (ht j).not_gt hj)
  have hd := (hwd τ hτ i).mono fun t (ht : τ < t) => hτ.trans ht.le
  -- That coordinate vanishes at `τ`.
  have hzero : w τ i = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => ?_) (hat i)
    obtain ⟨t, ht, ht'⟩ := (hi.and_eventually
      (hd.continuousWithinAt.tendsto.eventually (lt_mem_nhds hpos))).exists
    exact ht.not_gt ht'
  -- Its derivative at `τ` is positive, so it is positive just after `τ`: a contradiction.
  have hpos : 0 < du τ i - dv τ i := by
    have h1 := hineq τ hτ i
    have h2 : 0 ≤ ∑ j ∈ N i, a τ i j * (w τ j - w τ i) := Finset.sum_nonneg fun j hj =>
      mul_nonneg (ha τ hτ i j hj) (by rw [hzero, sub_zero]; exact hat j)
    simp only [hw, mul_sub, Finset.sum_sub_distrib] at h2 h1 ⊢
    linarith
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ)).1 hd
  obtain ⟨t, ht, ht'⟩ := (hi.and_eventually ((hslope.eventually (lt_mem_nhds hpos)).and
    self_mem_nhdsWithin)).exists
  rw [slope_def_field, hzero, sub_zero] at ht'
  exact ht.not_gt ((div_pos_iff_of_pos_right (sub_pos.2 ht'.2)).1 ht'.1)
