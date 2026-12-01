import OMAReductions.R_oeis_a393028_R1

/-!
# Two representations through 739601

Build a bit set of sums from bases 2 through 15, with strictly decreasing exponents
between 8 and 3. Add one square of a larger base. When n and n−1 both occur, prefix
the second representation by a power of 1. The remaining 44 cases have explicit witnesses.
-/

open OMA.S_oeis_a393028

/-- Combine the represented positions for each choice. -/
private def unionBits {α : Type} (choices : List α) (bits : α → ℕ) : ℕ :=
  choices.foldr (fun c rest => bits c ||| rest) 0

/-- A set position comes from one of the choices. -/
private lemma unionBits_spec {α : Type} (choices : List α) (bits : α → ℕ) (n : ℕ) :
    (unionBits choices bits).testBit n = true ↔ ∃ c ∈ choices, (bits c).testBit n = true := by
  induction choices with
  | nil => simp [unionBits]
  | cons c l ih =>
    simp only [unionBits, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at ih ⊢
    rw [ih]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- A prefix uses bases below b and exponents at least e, in the required order. -/
private def Prefix (b e : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ l, 2 ≤ p.1 ∧ p.1 < b ∧ e ≤ p.2) ∧
    l.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)

/-- Weight of a list of base–exponent pairs. -/
private def weight (l : List (ℕ × ℕ)) : ℕ := (l.map fun p => p.1^p.2).sum

/-- A new larger base can be appended when its exponent is smaller. -/
private lemma append_prefix {b a e j : ℕ} {l : List (ℕ × ℕ)}
    (hl : Prefix b (j + 1) l) (hba : b ≤ a) (ha : 2 ≤ a) (he : e ≤ j) :
    Prefix (a + 1) e (l ++ [(a, j)]) := by
  refine ⟨?_, List.pairwise_append.mpr ⟨hl.2, by simp, ?_⟩⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨h₁, h₂, h₃⟩ := hl.1 p hp
      exact ⟨h₁, by omega, by omega⟩
    · simp only [List.mem_singleton] at hp
      subst p
      exact ⟨ha, by omega, he⟩
  · intro p hp q hq
    simp only [List.mem_singleton] at hq
    subst q
    exact ⟨((hl.1 p hp).2.1).trans_le hba, by have := (hl.1 p hp).2.2; omega⟩

/-- Extend one table entry using the next base and an exponent from e through 8. -/
private def extend (old : Array ℕ) (a e : ℕ) : ℕ :=
  old[e]! ||| unionBits (List.range' e (9 - e)) fun j =>
    if a^j ≤ 739601 then old[j + 1]! <<< a^j else 0

/-- Each entry e stores sums whose exponents are at least e. -/
private def table : ℕ → Array ℕ
  | 0 => Array.replicate 10 1
  | b + 1 => Array.ofFn fun e : Fin 10 => extend (table b) (b + 2) e.val

/-- Each set position in a table entry has a prefix of the stated form. -/
private lemma table_sound (b e n : ℕ) (he : e < 10) (h : ((table b)[e]!).testBit n = true) :
    ∃ l : List (ℕ × ℕ), Prefix (b + 2) e l ∧ weight l = n := by
  induction b generalizing e n with
  | zero =>
    have hzero : (1 : ℕ).testBit n = true := by simpa [table, getElem!_pos, he] using h
    exact ⟨[], by simp [Prefix], (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hzero).symm⟩
  | succ b ih =>
    have hnext : (extend (table b) (b + 2) e).testBit n = true := by
      simpa [table, getElem!_pos, he] using h
    unfold extend at hnext
    rw [Nat.testBit_or, Bool.or_eq_true] at hnext
    rcases hnext with h | h
    · obtain ⟨l, hp, hw⟩ := ih e n he h
      exact ⟨l, ⟨fun p hp' => by have := hp.1 p hp'; omega, hp.2⟩, hw⟩
    · obtain ⟨j, hj, h⟩ := (unionBits_spec _ _ _).mp h
      obtain ⟨hej, hj'⟩ := List.mem_range'_1.mp hj
      by_cases hv : (b + 2)^j ≤ 739601
      · rw [if_pos hv, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨l, hp, hw⟩ := ih (j + 1) (n - (b + 2)^j) (by omega) h.2
        refine ⟨l ++ [(b + 2, j)], append_prefix hp le_rfl (by omega) hej, ?_⟩
        simp only [weight, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton] at hw ⊢
        omega
      · simp [hv] at h

/-- Extend the prefixes by the square of a base between 16 and 860. -/
private def squares : ℕ :=
  unionBits (List.range' 16 845) fun z => ((table 14)[3]!) <<< z^2

/-- Every set position has a nonempty admissible list with all bases at least two. -/
private lemma squares_sound {n : ℕ} (h : squares.testBit n = true) :
    ∃ l : List (ℕ × ℕ), l ≠ [] ∧ (∀ p ∈ l, 2 ≤ p.1 ∧ 2 ≤ p.2) ∧
      l.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧ weight l = n := by
  obtain ⟨z, hz, h⟩ := (unionBits_spec _ _ _).mp h
  have hz' := (List.mem_range'_1.mp hz).1
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨l, hp, hw⟩ := table_sound 14 3 (n - z^2) (by decide) h.2
  have hlist := append_prefix (e := 2) (j := 2) hp hz' (by omega) le_rfl
  refine ⟨l ++ [(z, 2)], by simp, fun p hp' => ?_, hlist.2, ?_⟩
  · exact ⟨(hlist.1 p hp').1, (hlist.1 p hp').2.2⟩
  · simp only [weight, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton] at hw ⊢
    omega

/-- Two consecutive represented positions yield different admissible lists for the larger. -/
private lemma two_from_bits {n : ℕ} (hn : 0 < n)
    (h₁ : squares.testBit n = true) (h₂ : squares.testBit (n - 1) = true) : InSeq n := by
  obtain ⟨l, hl, ha, hp, hw⟩ := squares_sound h₁
  obtain ⟨m, hm, hb, hq, hv⟩ := squares_sound h₂
  cases m with
  | nil => exact (hm rfl).elim
  | cons p tail =>
    let m' := (1, p.2 + 1) :: p :: tail
    refine ⟨l, m', ?_, ⟨hl, ?_, hp, hw, ?_⟩, ?_⟩
    · intro eq
      have hl' : (1, p.2 + 1) ∈ l := by rw [eq]; simp [m']
      exact (by decide : ¬ 2 ≤ 1) (ha _ hl').1
    · exact fun q hq => ⟨by have := (ha q hq).1; omega, (ha q hq).2⟩
    · cases l with
      | nil => exact (hl rfl).elim
      | cons q rest =>
        have hq := (ha q (by simp)).1
        simp [show q.1 ≠ 1 by omega]
    · refine ⟨by simp [m'], ?_, List.pairwise_cons.mpr ⟨?_, hq⟩, ?_, by simp [m']⟩
      · intro q hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨le_rfl, by have := (hb p (by simp)).2; omega⟩
        · exact ⟨by have := (hb q hmem).1; omega, (hb q hmem).2⟩
      · intro q hmem
        refine ⟨by have := (hb q hmem).1; omega, ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem
        · omega
        · have := ((List.pairwise_cons.mp hq).1 q hmem).2
          omega
      · change weight m' = n
        simp only [m', weight, List.map_cons, List.sum_cons, one_pow] at hv ⊢
        omega

/-- Explicit pairs of representations for the positions outside the two-bit coverage. -/
private def fallback : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [(1544, [(1, 5), (2, 4), (11, 3), (14, 2)],
     [(2, 5), (4, 4), (10, 3), (16, 2)]),
   (1605, [(1, 7), (2, 6), (3, 5), (4, 4), (8, 3), (23, 2)],
     [(2, 8), (3, 5), (4, 4), (9, 3), (11, 2)]),
   (1606, [(1, 9), (2, 8), (3, 5), (4, 4), (9, 3), (11, 2)],
     [(2, 8), (5, 3), (35, 2)]),
   (1637, [(1, 5), (2, 4), (11, 3), (17, 2)],
     [(1, 7), (2, 6), (3, 5), (5, 4), (7, 3), (19, 2)]),
   (1638, [(2, 5), (4, 4), (5, 3), (35, 2)],
     [(2, 6), (3, 5), (11, 3)]),
   (1702, [(1, 7), (2, 6), (3, 4), (11, 3), (15, 2)],
     [(2, 7), (3, 5), (11, 3)]),
   (1703, [(2, 6), (3, 5), (6, 4), (10, 2)],
     [(2, 6), (6, 4), (7, 3)]),
   (1775, [(1, 7), (2, 6), (3, 4), (9, 3), (30, 2)],
     [(1, 8), (2, 7), (5, 3), (39, 2)]),
   (1776, [(2, 6), (3, 5), (4, 4), (9, 3), (22, 2)],
     [(2, 6), (7, 3), (37, 2)]),
   (1790, [(1, 6), (2, 5), (3, 4), (10, 3), (26, 2)],
     [(1, 7), (2, 6), (4, 5), (5, 3), (24, 2)]),
   (1791, [(2, 6), (3, 4), (5, 3), (39, 2)],
     [(2, 6), (3, 5), (10, 3), (22, 2)]),
   (1798, [(1, 8), (2, 7), (3, 5), (4, 4), (9, 3), (21, 2)],
     [(1, 8), (2, 7), (3, 5), (5, 4), (8, 3), (17, 2)]),
   (1799, [(2, 6), (3, 5), (6, 4), (14, 2)],
     [(1, 8), (2, 7), (3, 6), (5, 4), (6, 3), (10, 2)]),
   (1800, [(2, 4), (10, 3), (28, 2)],
     [(2, 5), (4, 4), (6, 3), (36, 2)]),
   (1854, [(1, 6), (2, 5), (5, 4), (10, 3), (14, 2)],
     [(1, 8), (2, 7), (3, 6), (8, 3), (22, 2)]),
   (1855, [(2, 6), (3, 3), (42, 2)],
     [(2, 7), (3, 4), (5, 3), (39, 2)]),
   (1861, [(1, 6), (2, 5), (4, 3), (42, 2)],
     [(1, 8), (2, 7), (4, 5), (8, 3), (14, 2)]),
   (1862, [(1, 9), (2, 8), (3, 5), (5, 4), (8, 3), (15, 2)],
     [(2, 8), (4, 4), (5, 3), (35, 2)]),
   (1891, [(1, 7), (2, 6), (3, 4), (4, 3), (41, 2)],
     [(1, 7), (2, 6), (4, 4), (9, 3), (29, 2)]),
   (1892, [(2, 4), (3, 3), (43, 2)],
     [(2, 5), (11, 3), (23, 2)]),
   (1918, [(1, 6), (2, 5), (4, 4), (9, 3), (30, 2)],
     [(1, 6), (2, 5), (9, 3), (34, 2)]),
   (1919, [(2, 5), (3, 4), (5, 3), (41, 2)],
     [(2, 7), (3, 3), (42, 2)]),
   (1926, [(1, 8), (2, 7), (3, 6), (5, 4), (7, 3), (10, 2)],
     [(1, 9), (2, 8), (3, 5), (4, 4), (9, 3), (21, 2)]),
   (1927, [(2, 5), (4, 4), (7, 3), (36, 2)],
     [(2, 5), (6, 4), (7, 3), (16, 2)]),
   (1982, [(1, 6), (2, 5), (5, 4), (10, 3), (18, 2)],
     [(1, 8), (2, 7), (3, 4), (11, 3), (21, 2)]),
   (1983, [(2, 6), (3, 5), (10, 3), (26, 2)],
     [(2, 8), (3, 4), (5, 3), (39, 2)]),
   (2046, [(1, 7), (2, 6), (3, 4), (10, 3), (30, 2)],
     [(2, 6), (3, 5), (6, 4), (7, 3), (10, 2)]),
   (2047, [(2, 6), (3, 5), (4, 4), (10, 3), (22, 2)],
     [(1, 7), (2, 6), (3, 5), (6, 4), (7, 3), (10, 2)]),
   (2078, [(1, 5), (2, 4), (5, 3), (44, 2)],
     [(1, 8), (2, 7), (3, 6), (4, 3), (34, 2)]),
   (2079, [(2, 6), (3, 5), (11, 3), (21, 2)],
     [(2, 7), (3, 6), (4, 4), (5, 3), (29, 2)]),
   (2117, [(1, 7), (2, 6), (3, 3), (45, 2)],
     [(1, 7), (2, 6), (3, 5), (5, 4), (7, 3), (29, 2)]),
   (2118, [(1, 8), (2, 7), (3, 5), (5, 4), (10, 3), (11, 2)],
     [(2, 7), (4, 5), (5, 3), (29, 2)]),
   (2383, [(1, 8), (2, 7), (3, 4), (9, 3), (38, 2)],
     [(1, 8), (2, 7), (3, 6), (5, 4), (30, 2)]),
   (2384, [(2, 4), (4, 3), (48, 2)],
     [(2, 4), (7, 3), (45, 2)]),
   (3006, [(1, 9), (2, 8), (3, 5), (4, 4), (9, 3), (39, 2)],
     [(1, 9), (2, 8), (3, 5), (5, 4), (8, 3), (37, 2)]),
   (3007, [(2, 6), (3, 3), (54, 2)],
     [(2, 6), (3, 5), (4, 4), (10, 3), (38, 2)]),
   (3134, [(1, 6), (2, 5), (4, 4), (9, 3), (46, 2)],
     [(1, 7), (2, 6), (5, 4), (10, 3), (38, 2)]),
   (3135, [(2, 7), (3, 4), (13, 3), (27, 2)],
     [(2, 7), (3, 5), (10, 3), (42, 2)]),
   (3167, [(1, 5), (2, 4), (5, 3), (55, 2)],
     [(1, 8), (2, 7), (3, 5), (6, 4), (7, 3), (34, 2)]),
   (3168, [(2, 4), (7, 3), (53, 2)],
     [(2, 5), (56, 2)]),
   (3198, [(1, 7), (2, 6), (4, 5), (5, 4), (10, 3), (22, 2)],
     [(1, 8), (2, 7), (5, 4), (10, 3), (38, 2)]),
   (3199, [(2, 8), (3, 3), (54, 2)],
     [(2, 8), (3, 5), (4, 4), (10, 3), (38, 2)]),
   (3262, [(2, 5), (7, 4), (9, 3), (10, 2)],
     [(1, 6), (2, 5), (9, 3), (50, 2)]),
   (3263, [(2, 5), (3, 4), (5, 3), (55, 2)],
     [(1, 6), (2, 5), (7, 4), (9, 3), (10, 2)])]

/-- Check both representations and their distinctness in one row. -/
private def validRow (r : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
  r.2.1 ≠ r.2.2 ∧ IsRep r.1 r.2.1 ∧ IsRep r.1 r.2.2

private instance (r : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) : Decidable (validRow r) := by
  unfold validRow IsRep
  infer_instance

set_option maxRecDepth 8192 in
/-- The pairs listed in the fallback table are valid witnesses. -/
private lemma fallback_valid : ∀ r ∈ fallback, validRow r := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- Cover the target interval by consecutive sums and the finite fallback table. -/
private lemma coverage :
    let mask : ℕ := (2^739602 - 1) ^^^ (2^1544 - 1)
    (((squares &&& (squares <<< 1)) ||| unionBits fallback (fun r => 2^r.1)) &&& mask) = mask := by
  decide +kernel

/-- The bounded range consists entirely of terms of A393028. -/
theorem OMA.solution : OMA.R_oeis_a393028_R1.H1 := by
  intro n hlow hhigh
  have hn : 1 ≤ n := by omega
  have h := congrArg (fun a : ℕ => a.testBit n) coverage
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hhigh, decide_eq_false (show ¬ n < 1544 by omega), Bool.and_true,
    Bool.xor_false, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨hb₁, hb₂⟩ | hf
  · rw [Nat.testBit_shiftLeft, decide_eq_true hn, Bool.true_and] at hb₂
    exact two_from_bits (by omega) hb₁ hb₂
  · obtain ⟨r, hr, hx⟩ := (unionBits_spec _ _ _).mp hf
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hx
    exact hx ▸ ⟨r.2.1, r.2.2, fallback_valid r hr⟩
