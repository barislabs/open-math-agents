import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases

/-!
Semantic roots and ordered RUP inference for the mixed central packet.
Credit: AI agents by Baris Ari. This adapts the landed fastnormal1 sibling
Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1, Apache 2.0.
The source geometry is Szekeres and Peters, ANZIAM J. 48 (2006), 151–164.
-/

namespace OMA.MixedCupCapCertificate

private abbrev Clause := Nat × Nat

private def Holds (val : Nat → Bool) (p : Clause) : Prop :=
  ∃ i, (p.1.testBit i = true ∧ val i = true) ∨ (p.2.testBit i = true ∧ val i = false)

private def Extends (val : Nat → Bool) (known : Clause) : Prop :=
  (∀ i, known.1.testBit i = true → val i = true) ∧
  (∀ i, known.2.testBit i = true → val i = false)

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)

private def remaining (p known : Clause) : Clause := (clearBits p.1 known.2, clearBits p.2 known.1)

/-- Removing literals already known to be false preserves a satisfied clause. -/
private theorem remaining_sound {val : Nat → Bool} {p known : Clause}
    (hv : Holds val p) (hk : Extends val known) : Holds val (remaining p known) := by
  rcases hv with ⟨i, ⟨hi, he⟩ | ⟨hi, he⟩⟩
  · have hnot : known.2.testBit i = false :=
      Bool.eq_false_iff.mpr fun hn => by simpa [he] using hk.2 i hn
    exact ⟨i, Or.inl ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩
  · have hnot : known.1.testBit i = false :=
      Bool.eq_false_iff.mpr fun hn => by simpa [he] using hk.1 i hn
    exact ⟨i, Or.inr ⟨by simp [remaining, clearBits, Nat.testBit_xor, hi, hnot], he⟩⟩

/-- An empty clause cannot hold under any valuation. -/
private theorem not_holds_empty (val : Nat → Bool) : ¬ Holds val (0, 0) := by
  simp [Holds]

private def point (i : Nat) : Nat := Nat.shiftLeft 1 i

/-- The singleton mask has exactly the requested bit. -/
@[simp] private theorem testBit_point (i j : Nat) : (point i).testBit j = decide (i = j) := by
  simp [point, Nat.shiftLeft_eq, Nat.testBit_two_pow]

/-- Adding a known bit preserves agreement with the valuation. -/
private theorem extend_mask {val : Nat → Bool} {mask i : Nat} {b : Bool}
    (h : ∀ j, mask.testBit j = true → val j = b) (hi : val i = b) :
    ∀ j, (mask ||| point i).testBit j = true → val j = b := by
  intro j hj
  simp only [Nat.testBit_or, testBit_point, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (h j) (fun e => e ▸ hi)

private def unitPropagate (database : Nat → Clause) (known : Clause) : List (Nat × Nat) → Bool
  | [] => false
  | (i, unit) :: rest =>
    let (p, n) := remaining (database i) known
    if p = 0 ∧ n = 0 then true
    else if n = 0 ∧ p = point unit then
      unitPropagate database (known.1 ||| p, known.2) rest
    else if p = 0 ∧ n = point unit then
      unitPropagate database (known.1, known.2 ||| n) rest
    else false

/-- Satisfied hints and a consistent assignment cannot propagate to a conflict. -/
private theorem unitPropagate_sound {database : Nat → Clause} {val : Nat → Bool}
    {known : Clause} {hints : List (Nat × Nat)} (hk : Extends val known)
    (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database known hints = true) : False := by
  induction hints generalizing known with
  | nil => simp [unitPropagate] at checked
  | cons hint rest ih =>
    rcases hint with ⟨i, unit⟩
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp hh
    have hr := remaining_sound head hk
    simp only [unitPropagate] at checked
    generalize hpn : remaining (database i) known = pair at hr checked
    rcases pair with ⟨p, n⟩
    split at checked
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact not_holds_empty val hr
    next =>
      split at checked
      next h =>
        obtain ⟨rfl, rfl⟩ := h
        refine ih ?_ tail checked
        exact ⟨extend_mask hk.1 (by simpa [Holds] using hr), hk.2⟩
      next =>
        split at checked
        next h =>
          obtain ⟨rfl, rfl⟩ := h
          refine ih ?_ tail checked
          exact ⟨hk.1, extend_mask hk.2 (by simpa [Holds] using hr)⟩
        next => contradiction

/-- A successful ordered unit-propagation check proves the inferred clause. -/
theorem replay_sound {database : Nat → Clause} {clause : Clause}
    {hints : List (Nat × Nat)} {val : Nat → Bool}
    (hh : ∀ i ∈ hints, Holds val (database i.1))
    (checked : unitPropagate database (clause.2, clause.1) hints = true) :
    Holds val clause := by
  by_contra h
  apply unitPropagate_sound (val := val) (known := (clause.2, clause.1)) ?_ hh checked
  simp only [Holds, not_exists, not_or, not_and] at h
  exact ⟨fun i hi => by simpa using (h i).2 hi, fun i hi => by simpa using (h i).1 hi⟩

private def addLiteral (i : Nat) (b : Bool) (clause : Clause) : Clause :=
  if b then (point i ||| clause.1, clause.2) else (clause.1, point i ||| clause.2)

/-- Adding a literal disjoins it with the existing clause. -/
private theorem holds_add (val : Nat → Bool) (i : Nat) (b : Bool) (clause : Clause) :
    Holds val (addLiteral i b clause) ↔ val i = b ∨ Holds val clause := by
  cases b <;>
    simp [addLiteral, Holds, Nat.testBit_or, or_and_right, exists_or, or_assoc, or_left_comm]

private def ofLiterals : List (Nat × Bool) → Clause
  | [] => (0, 0)
  | (i, b) :: rest => addLiteral i b (ofLiterals rest)

/-- A mask clause holds exactly when one of its encoded literals holds. -/
private theorem holds_ofLiterals (val : Nat → Bool) (xs : List (Nat × Bool)) :
    Holds val (ofLiterals xs) ↔ ∃ l ∈ xs, val l.1 = l.2 := by
  induction xs with
  | nil => simp [ofLiterals, not_holds_empty]
  | cons l ls ih =>
    cases l
    simp [ofLiterals, holds_add, ih]

private abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : Coloring) : Prop := ∀ a b c d, a < b → b < c → c < d →
  (h a b c = h a b d ∧ h a b d = h a c d) ∨
  (h a b c = h a b d ∧ h a c d = h b c d) ∨
  (h a b d = h a c d ∧ h a c d = h b c d)

private def CupCap (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private def Anchors (h : Coloring) : Prop :=
  h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 7 8 9 = false

private def atom (a b c : Fin 16) : Nat := 256 * a.val + 16 * b.val + c.val

private def value (h : Coloring) (i : Nat) : Bool :=
  h (Fin.ofNat 16 (i / 256)) (Fin.ofNat 16 (i / 16)) (Fin.ofNat 16 i)

/-- Reading the three packed labels recovers their original sign. -/
@[simp] private theorem value_atom (h : Coloring) (a b c : Fin 16) :
    value h (atom a b c) = h a b c := by
  unfold value atom
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> omega

private def lit (a b c : Fin 16) (bval : Bool) : Nat × Bool := (atom a b c, bval)

/-- An out-of-range tag yields a tautology. -/
private theorem block_if (val : Nat → Bool) (test : Prop) [Decidable test]
    (xs : List (Nat × Bool)) (hs : test → ∃ l ∈ xs, val l.1 = l.2) :
    Holds val (ofLiterals (if test then xs else [(0, true), (0, false)])) := by
  rw [holds_ofLiterals]
  split
  · exact hs ‹test›
  · refine ⟨(0, val 0), ?_, rfl⟩
    cases hv : val 0 <;> simp

private def packetVariables (a b c d : Fin 16) : Fin 4 → Nat × Nat × Nat :=
  ![(atom a b d, atom a c d, atom b c d), (atom a b c, atom a c d, atom b c d),
    (atom a b c, atom a b d, atom b c d), (atom a b c, atom a b d, atom a c d)]

private def packetLits (a b c d : Fin 16) (skip : Fin 4) (flip : Bool) : List (Nat × Bool) :=
  let (i, j, k) := packetVariables a b c d skip
  [(i, !flip), (j, flip), (k, !flip)]

/-- The packet rule excludes both alternating patterns in each of its four triples of signs. -/
private lemma packet_clause_sound (h : Coloring) (a b c d : Fin 16) (skip : Fin 4) (flip : Bool)
    (p : (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) :
    ∃ l ∈ packetLits a b c d skip flip, value h l.1 = l.2 := by
  fin_cases skip <;> cases flip <;> simp [packetLits, packetVariables] <;> grind

private def guard (p : Prop) [Decidable p] (xs : List (Nat × Bool)) : List (Nat × Bool) :=
  if p then xs else [(0, true), (0, false)]

private def slot (w j : Nat) : Fin 16 := Fin.ofNat 16 (w >>> (5 + 4 * j))

/-- The low five bits specify the clause family; successive nibbles specify its labels. -/
private def premise (w : Nat) : List (Nat × Bool) :=
  let a := slot w 0
  let b := slot w 1
  let c := slot w 2
  let d := slot w 3
  let e := slot w 4
  let f := slot w 5
  match w % 32 with
  | 0 => [lit 6 7 8 true]
  | 1 => [lit 6 7 9 true]
  | 2 => [lit 7 8 9 false]
  | 13 => guard (a < b ∧ b < c ∧ c < d ∧ d < e)
      [lit a b c false, lit b c d false, lit c d e false]
  | 14 => guard (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f)
      [lit a b c true, lit b c d true, lit c d e true, lit d e f true]
  | 15 => guard (a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b)
      [lit a c d false, lit c d b false, lit a e f true, lit e f b true]
  | 16 => guard (a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b)
      [lit a c b false, lit a d e true, lit d e f true, lit e f b true]
  | i => guard (a < b ∧ b < c ∧ c < d)
      (packetLits a b c d (Fin.ofNat 4 ((i - 5) / 2)) (i % 2 == 0))

/-- Every tagged root holds under the mixed anchors in a counterexample to the cup-cap claim. -/
theorem premise_sound {h : Coloring} (hp : Packet h) (ha : Anchors h)
    (hc : ¬ CupCap h) (w : Nat) : Holds (value h) (ofLiterals (premise w)) := by
  unfold premise
  split
  · simpa [holds_ofLiterals, lit] using ha.1
  · simpa [holds_ofLiterals, lit] using ha.2.1
  · simpa [holds_ofLiterals, lit] using ha.2.2
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde⟩
    by_contra hn
    exact hc (.inl ⟨_, _, _, _, _, hab, hbc, hcd, hde, by simpa [lit, not_or] using hn⟩)
  · apply block_if
    rintro ⟨hab, hbc, hcd, hde, hef⟩
    by_contra hn
    exact hc (.inr (.inl ⟨_, _, _, _, _, _, hab, hbc, hcd, hde, hef,
      by simpa [lit, not_or] using hn⟩))
  · apply block_if
    rintro ⟨hac, hcd, hdb, hae, hef, hfb⟩
    by_contra hn
    exact hc (.inr (.inr (.inl ⟨_, _, _, _, _, _, hac, hcd, hdb, hae, hef, hfb,
      by simpa [lit, not_or] using hn⟩)))
  · apply block_if
    rintro ⟨hac, hcb, had, hde, hef, hfb⟩
    by_contra hn
    exact hc (.inr (.inr (.inr ⟨_, _, _, _, _, _, hac, hcb, had, hde, hef, hfb,
      by simpa [lit, not_or] using hn⟩)))
  · apply block_if
    rintro ⟨hab, hbc, hcd⟩
    exact packet_clause_sound h _ _ _ _ _ _ (hp _ _ _ _ hab hbc hcd)

end OMA.MixedCupCapCertificate

#print axioms OMA.MixedCupCapCertificate.premise_sound
#print axioms OMA.MixedCupCapCertificate.replay_sound
