import OMAReductions.R_oeis_a393028_R1

/-!
The two masks track sums with at least one and at least two ordered
representations. Groups with different first terms are disjoint. Prefixing
a normalised base-one term gives a second, disjoint family of representations.
-/

namespace OMA.A393028Prefix

open OMA.S_oeis_a393028

private abbrev Terms := List (ℕ × ℕ)
private abbrev Masks := ℕ × ℕ
private abbrev Family := ℕ → Terms → Prop

private def lowBits (width : ℕ) : ℕ := (1 <<< width) - 1

/-- The low mask keeps exactly the bits below its width. -/
private theorem testBit_lowBits (width n : ℕ) :
    (lowBits width).testBit n = decide (n < width) := by
  rw [lowBits, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private def combine (left right : Masks) : Masks :=
  (left.1 ||| right.1, (left.2 ||| right.2) ||| (left.1 &&& right.1))

private def shifted (m : Masks) (d : ℕ) : Masks :=
  ((m.1 <<< d) &&& lowBits 30000001, (m.2 <<< d) &&& lowBits 30000001)

private def Sound (m : Masks) (P : Family) : Prop :=
  (∀ n, m.1.testBit n = true → ∃ l, P n l) ∧
  (∀ n, m.2.testBit n = true → ∃ u v, u ≠ v ∧ P n u ∧ P n v)

/-- Adding representations to the family preserves soundness. -/
private theorem widen {m : Masks} {P Q : Family} (h : Sound m P)
    (hle : ∀ n l, P n l → Q n l) : Sound m Q := by
  constructor
  · intro n hn
    obtain ⟨l, hl⟩ := h.1 n hn
    exact ⟨l, hle n l hl⟩
  · intro n hn
    obtain ⟨u, v, hnuv, hu, hv⟩ := h.2 n hn
    exact ⟨u, v, hnuv, hle n u hu, hle n v hv⟩

/-- Two witnesses from disjoint families are necessarily distinct. -/
private theorem combine_sound {a b : Masks} {P Q : Family}
    (ha : Sound a P) (hb : Sound b Q) (hd : ∀ n l, P n l → Q n l → False) :
    Sound (combine a b) (fun n l => P n l ∨ Q n l) := by
  constructor
  · intro n hn
    simp only [combine, Nat.testBit_or, Bool.or_eq_true] at hn
    rcases hn with hl | hr
    · obtain ⟨l, hl⟩ := ha.1 n hl
      exact ⟨l, Or.inl hl⟩
    · obtain ⟨l, hr⟩ := hb.1 n hr
      exact ⟨l, Or.inr hr⟩
  · intro n hn
    simp only [combine, Nat.testBit_or, Nat.testBit_land, Bool.or_eq_true,
      Bool.and_eq_true] at hn
    rcases hn with (hl | hr) | ⟨hl, hr⟩
    · obtain ⟨u, v, he, hu, hv⟩ := ha.2 n hl
      exact ⟨u, v, he, Or.inl hu, Or.inl hv⟩
    · obtain ⟨u, v, he, hu, hv⟩ := hb.2 n hr
      exact ⟨u, v, he, Or.inr hu, Or.inr hv⟩
    · obtain ⟨u, hu⟩ := ha.1 n hl
      obtain ⟨v, hv⟩ := hb.1 n hr
      exact ⟨u, v, fun he => hd n v (he ▸ hu) hv, Or.inl hu, Or.inr hv⟩

/-- Shifting a mask adds the specified amount to each recorded sum. -/
private theorem shift_sound {a : Masks} {P : Family} (ha : Sound a P) (d : ℕ) :
    Sound (shifted a d) (fun n l => d ≤ n ∧ P (n - d) l) := by
  constructor
  · intro n hn
    simp only [shifted, Nat.testBit_land, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨u, hu⟩ := ha.1 (n - d) hn.1.2
    exact ⟨u, hn.1.1, hu⟩
  · intro n hn
    simp only [shifted, Nat.testBit_land, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨u, v, he, hu, hv⟩ := ha.2 (n - d) hn.1.2
    exact ⟨u, v, he, ⟨hn.1.1, hu⟩, hn.1.1, hv⟩

/-- An injective transformation preserves distinct witnesses. -/
private theorem transform {a : Masks} {P Q : Family} (ha : Sound a P)
    (f : Terms → Terms) (hf : Function.Injective f)
    (h : ∀ n l, P n l → Q n (f l)) : Sound a Q := by
  constructor
  · intro n hn
    obtain ⟨l, hl⟩ := ha.1 n hn
    exact ⟨f l, h n l hl⟩
  · intro n hn
    obtain ⟨u, v, he, hu, hv⟩ := ha.2 n hn
    exact ⟨f u, f v, fun hh => he (hf hh), h n u hu, h n v hv⟩

/-- Folding over distinct tags preserves the witnesses recorded by the masks. -/
private theorem fold_sound (indices : List ℕ) (hd : indices.Nodup)
    (m : ℕ → Masks) (P : ℕ → Family) (hs : ∀ j ∈ indices, Sound (m j) (P j))
    (sep : ∀ i j n l, i ≠ j → P i n l → P j n l → False) :
    Sound (indices.foldr (fun j acc => combine (m j) acc) (0, 0))
      (fun n l => ∃ j ∈ indices, P j n l) := by
  induction indices with
  | nil => simp [Sound]
  | cons j js ih =>
    obtain ⟨hnot, hj⟩ := List.nodup_cons.mp hd
    refine widen (combine_sound (hs j (by simp))
      (ih hj (fun i hi => hs i (by simp [hi]))) ?_) ?_
    · rintro n l hp ⟨i, hi, hq⟩
      exact sep j i n l (fun he => hnot (he.symm ▸ hi)) hp hq
    · rintro n l (hl | ⟨i, hi, hl⟩)
      · exact ⟨j, by simp, hl⟩
      · exact ⟨i, by simp [hi], hl⟩

private def Good (b e n : ℕ) (l : Terms) : Prop :=
  (∀ p ∈ l, (b ≤ p.1 ∧ p.1 ≤ 50) ∧ 3 ≤ p.2 ∧ p.2 ≤ e) ∧
    l.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧
    (l.map fun p => p.1 ^ p.2).sum = n

private def Starts (b e n : ℕ) (l : Terms) : Prop :=
  ∃ u, l = (b, e) :: u ∧ b ^ e ≤ n ∧
    Good (b + 1) (e - 1) (n - b ^ e) u ∧ 3 ≤ e

private def piece (b : ℕ) (prev : Vector Masks 25) (e : ℕ) : Masks :=
  if h : 3 ≤ e ∧ e < 25 then
    if b ^ e ≤ 30000000 then shifted (prev.get ⟨e - 1, by omega⟩) (b ^ e) else (0, 0)
  else (0, 0)

private def table : ℕ → Vector Masks 25
  | 0 => Vector.ofFn (fun _ => (1, 0))
  | k + 1 =>
    let prev := table k
    Vector.ofFn fun c =>
      combine (prev.get c) ((List.range (c.val + 1)).foldr
        (fun e acc => combine (piece (50 - k) prev e) acc) (0, 0))

/-- A table row describes bounded bases and decreasing exponents. -/
private theorem table_sound (k : ℕ) (hk : k ≤ 49) (c : Fin 25) :
    Sound ((table k).get c) (Good (51 - k) c.val) := by
  induction k generalizing c with
  | zero =>
    change Sound (table 0)[c.val] (Good (51 - 0) c.val)
    simp only [table, Vector.getElem_ofFn, Sound, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro _ rfl
      exact ⟨[], by simp [Good]⟩
    · simp
  | succ k ih =>
    let b := 50 - k
    have hbase : b + 1 = 51 - k := by dsimp [b]; omega
    have hnow : 51 - (k + 1) = b := by dsimp [b]; omega
    rw [hnow]
    change Sound (table (k + 1))[c.val] (Good b c.val)
    simp only [table, Vector.getElem_ofFn]
    have ha := ih (by omega) c
    have hb (e : ℕ) (he : e ∈ List.range (c.val + 1)) :
        Sound (piece b (table k) e) (Starts b e) := by
      unfold piece
      split
      next he' =>
        split
        · refine transform (shift_sound (ih (by omega) ⟨e - 1, by omega⟩) (b ^ e))
            ((b, e) :: ·) ?_ ?_
          · exact fun _ _ h => (List.cons.inj h).2
          · rintro n u ⟨hlo, hu⟩
            change Good (51 - k) (e - 1) (n - b ^ e) u at hu
            exact ⟨u, rfl, hlo, hbase.symm ▸ hu, he'.1⟩
        · simp [Sound]
      next => simp [Sound]
    have hfold := fold_sound _ (List.nodup_range) _ (Starts b) hb (by
      rintro i j n l he ⟨u, rfl, _⟩ ⟨v, hv, _⟩
      exact he (congrArg Prod.snd (List.cons.inj hv).1))
    refine widen (combine_sound ha hfold ?_) ?_
    · rintro n l hl ⟨j, hj, u, rfl, hu⟩
      have hb' := (hl.1 (b, j) (by simp)).1.1
      omega
    · intro n l hl
      rcases hl with ⟨hpos, horder, hsum⟩ | ⟨j, hj, u, rfl, hjn, ⟨hpos, horder, hsum⟩, hj3⟩
      · exact ⟨fun p hp => by have := hpos p hp; omega, horder, hsum⟩
      · have hjc : j ≤ c.val := by simpa [List.mem_range, Nat.lt_succ_iff] using hj
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨⟨le_rfl, by dsimp [b]; omega⟩, hj3, hjc⟩
          · obtain ⟨⟨hlo, hup⟩, hmin, hmax⟩ := hpos p hp
            exact ⟨⟨by omega, hup⟩, hmin, by omega⟩
        · exact List.pairwise_cons.mpr ⟨fun p hp => by have := hpos p hp; omega, horder⟩
        · simp only [List.map_cons, List.sum_cons, hsum]
          omega

private def prependOne (l : Terms) : Terms := (1, (l.headD (1, 2)).2 + 1) :: l

private def WithOne (n : ℕ) (l : Terms) : Prop :=
  ∃ u, l = prependOne u ∧ 1 ≤ n ∧ Good 2 24 (n - 1) u

private def covered : Masks :=
  let hits := (table 49).get ⟨24, by decide⟩
  combine hits (shifted hits 1)

/-- Adding a normalised base-one term gives a disjoint family. -/
private theorem covered_sound : Sound covered (fun n l => Good 2 24 n l ∨ WithOne n l) := by
  have h := table_sound 49 le_rfl ⟨24, by decide⟩
  exact combine_sound h (transform (shift_sound h 1) prependOne
    (fun _ _ he => (List.cons.inj he).2) (fun _ u hu => ⟨u, rfl, hu⟩)) (by
      rintro n l hu ⟨u, rfl, _, hv⟩
      have bad := (hu.1 _ (List.mem_cons_self ..)).1.1
      change 2 ≤ 1 at bad
      omega)

/-- Positive witnesses in either family satisfy the exact prefix constraints. -/
private theorem valid {n : ℕ} (hn : 1 < n) {l : Terms}
    (h : Good 2 24 n l ∨ WithOne n l) :
    IsRep n l ∧ ∀ p ∈ l, p.1 ≤ 50 ∧ 3 ≤ p.2 := by
  rcases h with ⟨hpos, hord, hsum⟩ | ⟨u, rfl, hlo, hpos, hord, hsum⟩
  · cases l with
    | nil => simp at hsum; omega
    | cons p ps =>
      have hp := (hpos p (by simp)).1.1
      refine ⟨⟨by simp, ?_, hord, hsum, ?_⟩, ?_⟩
      · intro q hq
        obtain ⟨⟨hl, _⟩, he, _⟩ := hpos q hq
        exact ⟨by omega, by omega⟩
      · simp only [List.head?_cons, Option.map_some, Option.some.injEq]
        omega
      · exact fun q hq => ⟨(hpos q hq).1.2, (hpos q hq).2.1⟩
  · cases u with
    | nil => simp at hsum; omega
    | cons p ps =>
      let z : ℕ × ℕ := (1, p.2 + 1)
      change IsRep n (z :: p :: ps) ∧ ∀ q ∈ z :: p :: ps, q.1 ≤ 50 ∧ 3 ≤ q.2
      have hfirst := (hpos p (by simp)).2.1
      have hbound : ∀ q ∈ z :: p :: ps, 1 ≤ q.1 ∧ q.1 ≤ 50 ∧ 3 ≤ q.2 := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · dsimp [z]; omega
        · obtain ⟨⟨hl, hu⟩, he, _⟩ := hpos q hq
          exact ⟨by omega, hu, he⟩
      refine ⟨⟨by simp, fun q hq => ⟨(hbound q hq).1, by have := (hbound q hq).2.2; omega⟩,
        ?_, ?_, by simp [z]⟩, fun q hq => (hbound q hq).2⟩
      · apply List.pairwise_cons.mpr
        refine ⟨fun q hq => ⟨by dsimp [z]; have := (hpos q hq).1.1; omega, ?_⟩, hord⟩
        dsimp [z]
        rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · exact ((List.pairwise_cons.mp hord).1 q hq).2.trans (by omega)
      · simp only [z, List.map_cons, List.sum_cons, one_pow] at ⊢
        simp only [List.map_cons, List.sum_cons] at hsum
        omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- All required prefix sums have two representations. -/
private theorem coverage :
    ((covered.2 >>> 737001) &&& lowBits 29263000) = lowBits 29263000 := by
  decide +kernel

end OMA.A393028Prefix

open OMA.A393028Prefix in
/-- Certify the bounded prefixes used for subsequent square translations. -/
theorem OMA.solution : OMA.R_oeis_a393028_R1.H2 := by
  intro n hlo hhi
  have hpos : n - 737001 < 29263000 := by omega
  have index : 737001 + (n - 737001) = n := by omega
  have bit := congrArg (fun m : ℕ => m.testBit (n - 737001)) coverage
  simp only [Nat.testBit_land, Nat.testBit_shiftRight, testBit_lowBits,
    decide_eq_true hpos, Bool.and_true, index] at bit
  obtain ⟨u, v, hne, hu, hv⟩ := covered_sound.2 n bit
  exact ⟨u, v, hne, valid (by omega) hu, valid (by omega) hv⟩
