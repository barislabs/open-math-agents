import OMAStatements.S_oeis_a060897
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Howroyd's generating function for opposite-quadrant walks

Source: https://oeis.org/A060897 (David W. Wilson, OEIS Foundation, CC BY-SA 4.0).
Generating function attributed to Andrew Howroyd, 5 January 2023.
Credit: AI agents by Baris Ari (@barislabs).

A walk visiting nonzero points in both quadrants first changes quadrant on a step out
of the origin. Cut just before that step and reflect the prefix if it lies in the third quadrant.
This gives a nonempty first-quadrant return and a nonempty suffix. The suffix's first
step determines the original quadrant of the prefix. Single-quadrant walks contribute
the other summand in A − 1 = 2(B − 1) + (R − 1)(A − 1).
-/

namespace OMA.S_oeis_a060897

private abbrev Point := ℤ × ℤ
private abbrev Word := List Step

private def side (b : Bool) : Point → Prop := if b then first else third

private def allowed (p : Point) : Prop := first p ∨ third p

private def flipStep : Step → Step := ![1, 0, 3, 2]

private def flip (w : Word) : Word := w.map flipStep

/-- Reflecting twice restores every step of a walk. -/
private lemma flip_involutive : Function.Involutive flip :=
  List.map_involutive_iff.mpr (by intro s; fin_cases s <;> decide)

/-- Reflection preserves length. -/
@[simp] private lemma flip_length (w : Word) : (flip w).length = w.length := by
  simp [flip]

/-- The empty walk ends at the origin. -/
@[simp] private lemma endpoint_nil : endpoint ([] : Word) = 0 := rfl

/-- Endpoints add under concatenation. -/
private lemma endpoint_append (u v : Word) : endpoint (u ++ v) = endpoint u + endpoint v := by
  simp [endpoint]

/-- A one-step walk ends at its displacement. -/
private lemma endpoint_singleton (s : Step) : endpoint [s] = s.delta := by
  simp [endpoint]

/-- Reflection negates the endpoint. -/
private lemma endpoint_flip (w : Word) : endpoint (flip w) = -endpoint w := by
  induction w with
  | nil => simp [flip, endpoint]
  | cons s w ih =>
    have hs : (flipStep s).delta = -s.delta := by fin_cases s <;> decide
    change endpoint ([flipStep s] ++ flip w) = -endpoint ([s] ++ w)
    rw [endpoint_append, endpoint_append, endpoint_singleton, endpoint_singleton, hs, ih,
      neg_add]

/-- The origin lies in each closed quadrant. -/
private lemma side_zero (b : Bool) : side b 0 := by
  cases b <;> simp [side, first, third]

/-- Either ordering of the two quadrants describes the allowed region. -/
private lemma side_or (b : Bool) (x : Point) : allowed x ↔ side b x ∨ side (!b) x := by
  cases b <;> simp [allowed, side, Or.comm]

/-- Reflection commutes with taking a prefix. -/
private lemma flip_take (w : Word) (k : ℕ) : (flip w).take k = flip (w.take k) := by
  simp [flip]

/-- Extending a prefix adds the displacement of the next step. -/
private lemma endpoint_take_succ {w : Word} {k : ℕ} (h : k < w.length) :
    endpoint (w.take (k + 1)) = endpoint (w.take k) + w[k].delta := by
  rw [List.take_succ_eq_append_getElem h, endpoint_append, endpoint_singleton]

/-- A unit step into a nonzero point of the opposite quadrant leaves the origin. -/
private lemma crossing_from_zero {p : Point} {b : Bool} (s : Step)
    (hp : side b p) (hq : side (!b) (p + s.delta)) (hne : p + s.delta ≠ 0) : p = 0 := by
  rcases p with ⟨x, y⟩
  cases b <;> fin_cases s <;>
    simp [side, first, third, Step.delta, Prod.add_def, Prod.ext_iff] at hp hq hne ⊢ <;> omega

private def starts (b : Bool) (w : Word) : Prop := side b (endpoint (w.take 1))

/-- A nonempty walk's first step determines its initial quadrant. -/
private def initial : Word → Bool
  | [] => true
  | s :: _ => decide (s = 0 ∨ s = 2)

/-- For a nonempty walk the first-step label agrees with its geometric quadrant. -/
private lemma starts_iff {b : Bool} {w : Word} (hne : w ≠ []) : starts b w ↔ initial w = b := by
  cases w with
  | nil => contradiction
  | cons s w =>
    simp only [starts, List.take_succ_cons, List.take_zero, endpoint_singleton, initial]
    cases b <;> fin_cases s <;> simp [side, first, third, Step.delta]

/-- The first step of a nonempty walk belongs to just one quadrant. -/
private lemma starts_exclusive {b : Bool} {w : Word} (hne : w ≠ [])
    (h : starts b w) : ¬ starts (!b) w := by
  simp_all [starts_iff hne]

/-- Appending a suffix preserves the quadrant of a nonempty prefix's first step. -/
private lemma starts_append {u v : Word} {b : Bool} (hne : u ≠ []) :
    starts b (u ++ v) ↔ starts b u := by
  have hlen : 1 ≤ u.length := List.length_pos_iff.mpr hne
  rw [starts, starts, List.take_append_of_le_length hlen]

/-- A prefix extending past the join contains a prefix of the suffix. -/
private lemma take_append_offset (u v : Word) (k : ℕ) :
    (u ++ v).take (u.length + k) = u ++ v.take k := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

/-- Both pieces have the same origin when the first piece returns there. -/
private lemma stays_append_iff {R : Point → Prop} {u v : Word} (hr : endpoint u = 0) :
    stays R (u ++ v) ↔ stays R u ∧ stays R v := by
  constructor
  · intro h
    exact ⟨fun k hk => by
      simpa only [List.take_append_of_le_length hk] using h k (by simp; omega),
      fun k hk => by
        simpa [take_append_offset, endpoint_append, hr] using h (u.length + k) (by simp; omega)⟩
  · rintro ⟨hu, hv⟩ k hk
    by_cases h : k ≤ u.length
    · simpa only [List.take_append_of_le_length h] using hu k h
    · have h' : k = u.length + (k - u.length) := by omega
      have hlen : k - u.length ≤ v.length := by simp at hk; omega
      rw [h', take_append_offset, endpoint_append, hr, zero_add]
      exact hv _ hlen

private def orient (b : Bool) (w : Word) : Word := if b then w else flip w

/-- Orienting twice restores the original walk. -/
private lemma orient_involutive (b : Bool) : Function.Involutive (orient b) := by
  intro w
  cases b <;> first | exact flip_involutive w | rfl

/-- Orientation preserves length. -/
@[simp] private lemma orient_length (b : Bool) (w : Word) : (orient b w).length = w.length := by
  cases b <;> simp [orient]

/-- Orientation preserves nonemptiness. -/
private lemma orient_ne_nil (b : Bool) {w : Word} (h : w ≠ []) : orient b w ≠ [] := by
  cases b <;> simp_all [orient, flip]

/-- Orientation preserves returns to the origin. -/
private lemma orient_end_zero (b : Bool) (w : Word) :
    endpoint (orient b w) = 0 ↔ endpoint w = 0 := by
  cases b <;> simp [orient, endpoint_flip]

/-- Orientation carries first-quadrant walks to the chosen quadrant. -/
private lemma orient_stays (b : Bool) (w : Word) :
    stays (side b) (orient b w) ↔ stays first w := by
  cases b <;> simp [orient, side, stays, flip_take, endpoint_flip, first, third]

/-- Every walk in a single quadrant lies in the allowed union. -/
private lemma side_to_both {b : Bool} {w : Word} (h : stays (side b) w) : stays allowed w :=
  fun k hk => (side_or b _).mpr (Or.inl (h k hk))

/-- A nonempty walk confined to one quadrant takes its first step there. -/
private lemma side_start {b : Bool} {w : Word} (h : stays (side b) w) (hne : w ≠ []) :
    starts b w := by
  exact h 1 (List.length_pos_iff.mpr hne)

private def mix (w : Word) : Prop := stays allowed w ∧ ∀ b, ¬ stays (side b) w

/-- The empty walk is confined to the first quadrant. -/
private lemma mix_ne_nil {w : Word} (h : mix w) : w ≠ [] := by
  rintro rfl
  exact h.2 true (by simp [stays, endpoint, side, first])

private def prefixSide (v : Word) : Bool := !initial v

/-- The reconstructed prefix belongs to the quadrant opposite the suffix's first step. -/
private lemma prefixSide_spec {v : Word} (hne : v ≠ []) : starts (!(prefixSide v)) v := by
  simp [starts_iff hne, prefixSide]

/-- A prefix ending before the join stays in the first piece's quadrant. -/
private lemma taken_join_stays {b : Bool} {u v : Word} (hu : stays (side b) u)
    {k : ℕ} (hk : k ≤ u.length) : side b (endpoint ((u ++ v).take k)) := by
  simpa only [List.take_append_of_le_length hk] using hu k hk

/-- The step just past the chosen return leaves the prefix's quadrant. -/
private lemma switch_outside {b : Bool} {u v : Word} (hr : endpoint u = 0) (hne : v ≠ [])
    (hs : starts (!b) v) : ¬ side b (endpoint ((u ++ v).take (u.length + 1))) := by
  rw [take_append_offset, endpoint_append, hr, zero_add]
  exact fun h => starts_exclusive hne h hs

/-- A return followed by a walk starting in the opposite quadrant yields a mixed walk. -/
private lemma joined_mix {b : Bool} {u v : Word} (hu : stays (side b) u) (hune : u ≠ [])
    (hur : endpoint u = 0) (hv : stays allowed v) (hvne : v ≠ []) (hs : starts (!b) v) :
    mix (u ++ v) := by
  have hboth := (stays_append_iff hur).mpr ⟨side_to_both hu, hv⟩
  have hvlen : 1 ≤ v.length := List.length_pos_iff.mpr hvne
  have hopen : ¬ stays (side b) (u ++ v) :=
    fun h => switch_outside hur hvne hs (h _ (by simp; omega))
  have hstarted := (starts_append (v := v) hune).mpr (side_start hu hune)
  have hne : u ++ v ≠ [] := by simp [hune]
  have hopp : ¬ stays (side (!b)) (u ++ v) :=
    fun h => starts_exclusive hne hstarted (side_start h hne)
  refine ⟨hboth, fun c => ?_⟩
  cases b <;> cases c <;> first | exact hopp | exact hopen

/-- Two first-switch decompositions of the same walk cut at the same length. -/
private lemma joined_prefix_length_eq {b : Bool} {u v u' v' : Word}
    (hu : stays (side b) u) (hur : endpoint u = 0) (hvne : v ≠ []) (hs : starts (!b) v)
    (hu' : stays (side b) u') (hur' : endpoint u' = 0) (hvne' : v' ≠ [])
    (hs' : starts (!b) v') (heq : u ++ v = u' ++ v') : u.length = u'.length := by
  apply Nat.le_antisymm
  · by_contra! h
    have h' := taken_join_stays (v := v) hu (by omega : u'.length + 1 ≤ u.length)
    exact switch_outside hur' hvne' hs' (heq ▸ h')
  · by_contra! h
    have h' := taken_join_stays (v := v') hu' (by omega : u.length + 1 ≤ u'.length)
    exact switch_outside hur hvne hs (heq.symm ▸ h')

/-- Cut just before the earliest visit outside the initial quadrant. -/
private lemma existsFirstSwitch {w : Word} {b : Bool} (hboth : stays allowed w)
    (hstart : starts b w) (hmix : ¬ stays (side b) w) :
    ∃ k, 0 < k ∧ k < w.length ∧ stays (side b) (w.take k) ∧
      endpoint (w.take k) = 0 ∧ starts (!b) (w.drop k) := by
  classical
  have hex : ∃ j, j ≤ w.length ∧ ¬ side b (endpoint (w.take j)) := by
    simpa only [stays, not_forall, exists_prop] using hmix

  have hbad := Nat.find_spec hex
  have hone : 1 < Nat.find hex := by
    by_contra hn
    have hj : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
    obtain hj | hj := hj
    · exact hbad.2 (by simpa only [hj, List.take_zero, endpoint_nil] using side_zero b)
    · exact hbad.2 (by simpa only [hj, starts] using hstart)
  let k := Nat.find hex - 1
  have hk : k + 1 = Nat.find hex := by dsimp [k]; omega
  have hkpos : 0 < k := by omega
  have hklen : k < w.length := by have := hbad.1; omega
  have hside : ∀ j ≤ k, side b (endpoint (w.take j)) := by
    intro j hj
    by_contra hneg
    exact Nat.find_min hex (show j < Nat.find hex by omega) ⟨by omega, hneg⟩
  have hbad' : ¬ side b (endpoint (w.take (k + 1))) := hk.symm ▸ hbad.2
  have hnext := ((side_or b _).mp (hboth (k + 1) (by omega))).resolve_left hbad'
  have hnextne : endpoint (w.take (k + 1)) ≠ 0 := fun he => hbad' (he ▸ side_zero b)

  rw [endpoint_take_succ hklen] at hnext hnextne
  have hzero := crossing_from_zero w[k] (hside k le_rfl) hnext hnextne
  refine ⟨k, hkpos, hklen, ?_, hzero, ?_⟩
  · intro j hj
    have hjk : j ≤ k := by simpa [List.length_take, Nat.min_eq_left hklen.le] using hj
    rw [List.take_take, Nat.min_eq_left hjk]
    exact hside j hjk
  · rw [starts, List.take_one_drop_eq_of_lt_length hklen, endpoint_singleton]
    simpa [hzero] using hnext

/-- Nonempty admissible step lists, graded by length. -/
private abbrev Words (P : List Step → Prop) (n : ℕ) :=
  {w : List Step // w.length = n ∧ P w ∧ w ≠ []}

/-- A word of a fixed length has a corresponding tuple of steps. -/
private def wordTuple {P : List Step → Prop} {n : ℕ}
    (w : Words P n) : Fin n → Step :=
  fun i => w.val.get (Fin.cast w.property.1.symm i)

/-- Reconstructing the list from its tuple gives the original word. -/
@[simp] private lemma ofFn_wordTuple {P : List Step → Prop} {n : ℕ}
    (w : Words P n) : List.ofFn (wordTuple w) = w.val := by
  rw [← List.ofFn_get w.val, List.ofFn_congr w.property.1]
  rfl

private instance {P : List Step → Prop} {n : ℕ} : Finite (Words P n) :=
  Finite.of_injective wordTuple fun x y h =>
    Subtype.ext (by simpa only [ofFn_wordTuple] using congrArg List.ofFn h)

/-- Removing the empty word subtracts exactly one from the series. -/
private lemma coeff_nonempty (P : List Step → Prop) (hP : P []) (n : ℕ) :
    PowerSeries.coeff n (series P - 1) = (Nat.card (Words P n) : ℤ) := by
  rw [map_sub, series, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero =>
      have : Nonempty {f : Fin 0 → Step // P (List.ofFn f)} :=
        ⟨⟨Fin.elim0, by simpa using hP⟩⟩

      have : IsEmpty (Words P 0) :=
        ⟨fun w => w.property.2.2 (List.length_eq_zero_iff.mp w.property.1)⟩
      rw [Nat.card_unique (α := {f : Fin 0 → Step // P (List.ofFn f)})]
      simp
  | succ n =>
      let e : Words P (n + 1) ≃ {f : Fin (n + 1) → Step // P (List.ofFn f)} :=
        { toFun := fun w =>
            ⟨wordTuple w, by simpa only [ofFn_wordTuple] using w.property.2.1⟩
          invFun := fun f =>
            ⟨List.ofFn f.val, List.length_ofFn, f.property, by
              intro h
              simpa using congrArg List.length h⟩
          left_inv := fun w => Subtype.ext (ofFn_wordTuple w)
          right_inv := fun f => Subtype.ext (List.ofFn_injective (ofFn_wordTuple _)) }
      simp [Nat.card_congr e]

private abbrev Returns (w : Word) : Prop := stays first w ∧ endpoint w = 0

private abbrev WalkPairs (n : ℕ) :=
  Σ d : ↥(Finset.antidiagonal n),
    Words Returns d.val.1 × Words (stays allowed) d.val.2

private abbrev Classified (n : ℕ) :=
  (Bool × Words (stays first) n) ⊕ WalkPairs n

private def combine {n : ℕ} : Classified n → Word
  | .inl (b, w) => orient b w.val
  | .inr ⟨_, u, v⟩ => orient (prefixSide v.val) u.val ++ v.val

/-- A signed first-quadrant walk remains in the selected quadrant. -/
private lemma pure_spec {n : ℕ} (b : Bool) (w : Words (stays first) n) :
    stays (side b) (orient b w.val) :=
  (orient_stays b w.val).mpr w.property.2.1

/-- Recombining a return and its admissible suffix visits both quadrants. -/
private lemma mixed_spec {n : ℕ} (x : WalkPairs n) : mix (combine (.inr x)) := by
  obtain ⟨d, u, v⟩ := x
  exact joined_mix ((orient_stays _ _).mpr u.property.2.1.1)
    (orient_ne_nil _ u.property.2.2) ((orient_end_zero _ _).mpr u.property.2.1.2)
    v.property.2.1 v.property.2.2 (prefixSide_spec v.property.2.2)

/-- The first step recovers the sign and a second reflection recovers the walk. -/
private lemma pure_injective {n : ℕ} (b c : Bool)
    (w z : Words (stays first) n) (h : orient b w.val = orient c z.val) :
    (b, w) = (c, z) := by
  have hne := orient_ne_nil b w.property.2.2
  have hb := side_start (pure_spec b w) hne
  have hc := side_start (pure_spec c z) (orient_ne_nil c z.property.2.2)
  have heq : b = c :=
    ((starts_iff hne).mp hb).symm.trans ((starts_iff hne).mp (h.symm ▸ hc))
  subst c
  exact congrArg (Prod.mk b) (Subtype.ext ((orient_involutive b).injective h))

/-- The first step and earliest switch recover the entire pair. -/
private lemma mixed_injective {n : ℕ} {x y : WalkPairs n}
    (heq : combine (.inr x) = combine (.inr y)) : x = y := by
  obtain ⟨d, u, v⟩ := x
  obtain ⟨e, u', v'⟩ := y
  let b := prefixSide v.val
  let c := prefixSide v'.val
  let p := orient b u.val
  let q := orient c u'.val
  change p ++ v.val = q ++ v'.val at heq
  have hp : stays (side b) p := (orient_stays _ _).mpr u.property.2.1.1
  have hq : stays (side c) q := (orient_stays _ _).mpr u'.property.2.1.1
  have hpne : p ≠ [] := orient_ne_nil _ u.property.2.2
  have hqne : q ≠ [] := orient_ne_nil _ u'.property.2.2
  have hpstart := (starts_append (v := v.val) hpne).mpr (side_start hp hpne)
  have hqstart := (starts_append (v := v'.val) hqne).mpr (side_start hq hqne)
  have hbc : b = c := by
    have hne : p ++ v.val ≠ [] := by simp [hpne]
    rw [starts_iff hne] at hpstart
    exact hpstart.symm.trans ((starts_iff hne).mp (heq.symm ▸ hqstart))
  have hlen : p.length = q.length := by
    apply joined_prefix_length_eq hp ((orient_end_zero _ _).mpr u.property.2.1.2)
      v.property.2.2 (prefixSide_spec v.property.2.2)
      (hbc.symm ▸ hq) ((orient_end_zero _ _).mpr u'.property.2.1.2) v'.property.2.2
      (hbc.symm ▸ prefixSide_spec v'.property.2.2) heq
  obtain ⟨hpq, hvv⟩ := List.append_inj heq hlen
  have huu : u.val = u'.val := by
    apply (orient_involutive b).injective
    exact hpq.trans (congrArg (fun s => orient s u'.val) hbc.symm)
  have hde : d = e := by
    apply Subtype.ext
    exact Prod.ext (u.property.1.symm.trans ((congrArg List.length huu).trans u'.property.1))
      (v.property.1.symm.trans ((congrArg List.length hvv).trans v'.property.1))
  cases hde
  exact congrArg (Sigma.mk d) (Prod.ext (Subtype.ext huu) (Subtype.ext hvv))

/-- Pure and mixed walks are disjoint, and both constructions are injective. -/
private lemma combine_injective (n : ℕ) : Function.Injective (@combine n) := by
  rintro (⟨b, w⟩ | x) (⟨c, z⟩ | y) heq
  · exact congrArg Sum.inl (pure_injective b c w z heq)
  · have hm := (mixed_spec y).2 b
    rw [← heq] at hm
    exact (hm (pure_spec b w)).elim
  · have hm := (mixed_spec x).2 c
    rw [heq] at hm
    exact (hm (pure_spec c z)).elim
  · exact congrArg Sum.inr (mixed_injective heq)

/-- Every mixed walk splits into a nonempty first-quadrant return and a suffix. -/
private lemma mix_has_parts {n : ℕ} {w : Word} (hwlen : w.length = n) (hmix : mix w) :
    ∃ x : WalkPairs n, combine (.inr x) = w := by
  let b := initial w
  have hs : starts b w := (starts_iff (mix_ne_nil hmix)).mpr rfl
  obtain ⟨k, hkpos, hklen, hu, hr, ht⟩ := existsFirstSwitch hmix.1 hs (hmix.2 b)
  let u := w.take k
  let v := w.drop k
  have hcat : u ++ v = w := List.take_append_drop k w
  have hune : u ≠ [] := by simp [u, List.take_eq_nil_iff, hkpos.ne', mix_ne_nil hmix]
  have hvne : v ≠ [] := by simpa [v, List.drop_eq_nil_iff] using hklen

  have hv : stays allowed v := (stays_append_iff hr).mp (hcat.symm ▸ hmix.1) |>.2
  have hs : prefixSide v = b := by simp [prefixSide, (starts_iff hvne).mp ht]
  have hlen : u.length + v.length = n := by
    simpa [List.length_append] using (congrArg List.length hcat).trans hwlen
  let d : ↥(Finset.antidiagonal n) := ⟨(u.length, v.length), Finset.mem_antidiagonal.mpr hlen⟩
  have hu' : stays first (orient b u) :=
    (orient_stays b (orient b u)).mp ((orient_involutive b u).symm ▸ hu)
  refine ⟨⟨d, ⟨orient b u, orient_length b u, ⟨hu', (orient_end_zero b u).mpr hr⟩,
      orient_ne_nil b hune⟩, ⟨v, rfl, hv, hvne⟩⟩, ?_⟩
  change orient (prefixSide v) (orient b u) ++ v = w
  rw [hs, orient_involutive b, hcat]

private def fromClassified (n : ℕ) (x : Classified n) :
    Words (stays allowed) n := by
  refine ⟨combine x, ?_⟩
  cases x with
  | inl x =>
      obtain ⟨b, w⟩ := x
      exact ⟨(orient_length b w.val).trans w.property.1, side_to_both (pure_spec b w),
        orient_ne_nil b w.property.2.2⟩
  | inr x =>
      obtain ⟨d, u, v⟩ := x
      have h := Finset.mem_antidiagonal.mp d.property
      have hmix := mixed_spec (⟨d, u, v⟩ : WalkPairs n)
      exact ⟨by simpa [combine, u.property.1, v.property.1] using h, hmix.1, mix_ne_nil hmix⟩

/-- Choose the initial quadrant of a pure walk, or cut a mixed walk at its first switch. -/
private noncomputable def classify (n : ℕ) :
    Words (stays allowed) n ≃ Classified n := by
  classical
  refine (Equiv.ofBijective (fromClassified n) ⟨?_, ?_⟩).symm
  · exact fun _ _ h => combine_injective n (congrArg Subtype.val h)
  · intro w
    by_cases h : ∃ b, stays (side b) w.val
    · obtain ⟨b, hb⟩ := h
      have hfirst : stays first (orient b w.val) :=
        (orient_stays b (orient b w.val)).mp ((orient_involutive b w.val).symm ▸ hb)
      refine ⟨.inl (b, ⟨orient b w.val, (orient_length b w.val).trans w.property.1, hfirst,
          orient_ne_nil b w.property.2.2⟩), Subtype.ext ?_⟩
      exact orient_involutive b w.val
    · have hmix : mix w.val := ⟨w.property.2.1, fun b hb => h ⟨b, hb⟩⟩
      obtain ⟨x, hx⟩ := mix_has_parts w.property.1 hmix
      exact ⟨.inr x, Subtype.ext hx⟩

end OMA.S_oeis_a060897

open OMA.S_oeis_a060897 in
/-- Howroyd's generating function for walks in two opposite quadrants. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a060897.main := by
  let A := stays allowed
  let B := stays first
  let R := Returns
  have hB : B [] := by simp [B, stays, first, endpoint]
  have hA : A [] := side_to_both (b := true) hB
  have hR : R [] := ⟨hB, rfl⟩

  have hcount : series A - 1 = 2 * (series B - 1) + (series R - 1) * (series A - 1) := by
    rw [two_mul]
    ext n
    simp only [map_add, PowerSeries.coeff_mul, coeff_nonempty A hA,
      coeff_nonempty B hB, coeff_nonempty R hR]
    let (d : ↥(Finset.antidiagonal n)) :
        Fintype (Words R d.val.1 × Words A d.val.2) :=
      Fintype.ofFinite _
    have h := Nat.card_congr (classify n)
    unfold Classified WalkPairs at h

    have hbool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    rw [Nat.card_sum, Nat.card_prod, hbool, Nat.card_sigma, two_mul] at h
    simp only [Nat.card_prod] at h
    rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal n) (fun d =>
      Nat.card (Words R d.1) * Nat.card (Words A d.2))] at h
    exact_mod_cast h
  change (2 - series R) * (series A - 1) = 2 * (series B - 1)
  calc
    _ = (series A - 1) - (series R - 1) * (series A - 1) := by ring
    _ = _ := sub_eq_of_eq_add hcount
