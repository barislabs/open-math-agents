import InitialPins
import ManyOneReductions
import ParameterMachine
import UnaryBlocks

/-!
# Polynomial-time TM2 for the initial input pins

AI agents by Baris Ari

Read the instance frame and emit its units while retaining a count of its cells.
Consume the three unary parameters, subtract the framed length and witness bound
from the width, and emit one empty-cell unit for every remaining cell. No unit
is emitted at a free witness position. A final reversal restores clause order.
The seeded variant reads its seed from the first unary field before writing pins.
-/

namespace OMA.S_opg_p_vs_np.InitialEmitter

open CnfSat Computability Function Turing
open TM2Tableau.RowWriter TM2Tableau.RowWriter.Unary
open CookLevinParameters (encodeDimensions parameterWord rowCount stackWidth stepLimit)

inductive Register
  | index | scratch | framed | left
  deriving DecidableEq

instance : Fintype Register :=
  Fintype.ofEquiv (Fin 4) {
    toFun := fun i => match i.val with
      | 0 => .index
      | 1 => .scratch
      | 2 => .framed
      | _ => .left
    invFun := fun
      | .index => 0
      | .scratch => 1
      | .framed => 2
      | .left => 3
    left_inv := by decide
    right_inv := by intro r; cases r <;> rfl }

private abbrev S := Store Register
private abbrev BlockCode := Block Register

private def state (base : ℕ) (raw out : Bits) (i framed left : ℕ) : S :=
  ⟨raw, out, fun
    | .index => base + 3 * i
    | .scratch => 0
    | .framed => framed
    | .left => left⟩

/-- Add a constant to every literal index without changing the clause structure. -/
def shift (base : ℕ) (f : Formula) : Formula :=
  f.map (List.map fun l => ⟨base + l.index, l.polarity⟩)

/-- A zero seed preserves the legacy formula. -/
@[simp] theorem shift_zero (f : Formula) : shift 0 f = f := by
  simp [shift]

/-- Shifting a concatenation preserves the boundary between its two formula blocks. -/
private theorem shift_append (base : ℕ) (a b : Formula) :
    shift base (a ++ b) = shift base a ++ shift base b := List.map_append

/-- The seeded unit keeps its header, polarity and terminators. -/
private theorem shift_pin (base i : ℕ) (v : Option Bool) :
    encodeFormula (shift base (pin i v)) = [true, true] ++
      ones (base + 3 * i + offset v) ++ [false, false] := by
  simp [shift, pin, encodeFormula, encodeLiteral, encodeIndex, List.append_assoc, Nat.add_assoc]

private abbrev unitBits (base i : ℕ) (v : Option Bool) := encodeFormula (shift base (pin i v))

section

variable (base : ℕ)

private def withOutput (s : S) (out : Bits) : S := {s with rev := out.reverse ++ s.rev}

/-- Replacing the input stack preserves every counter and the reversed output. -/
private theorem state_raw (raw raw' out : Bits) (i f l : ℕ) :
    update (state base raw out i f l).stacks .raw raw' = (state base raw' out i f l).stacks :=
  set_stack_raw ..

/-- All literal lengths include a header, polarity and two terminators. -/
private theorem pin_length (i : ℕ) (v : Option Bool) :
    (unitBits base i v).length ≤ base + 3 * i + 6 := by
  rw [unitBits, shift_pin]
  cases v with
  | none => simp [offset]
  | some b => cases b <;> simp [offset]

/-- Copy a cell base into the output and restore it after adding the value offset. -/
private def writeUnit (v : Option Bool) : BlockCode :=
  (emit [true, true]).seq <| (sweep .index [.scratch] true).seq <|
    (emit (ones (offset v) ++ [false, false])).seq (sweep .scratch [.index])

private theorem writeUnit_run (raw out : Bits) (i f l : ℕ) (v : Option Bool) :
    Run (writeUnit v) (state base raw out i f l)
      (withOutput (state base raw out i f l) (unitBits base i v)) (4 * base + 12 * i + 4) := by
  let s := state base raw out i f l
  let a := withOutput s [true, true]
  let b := (a.set .index 0).addMarks [.scratch] (base + 3 * i) true
  let d := withOutput b (ones (offset v) ++ [false, false])
  have h₁ : Run (emit [true, true]) s a 1 := emit_run s _
  have h₂ : Run (sweep .index [.scratch] true) a b (2 * (base + 3 * i) + 1) :=
    sweep_run a _ _ (by decide) true
  have h₃ : Run (emit (ones (offset v) ++ [false, false])) b d 1 := emit_run b _
  have hd : d.count .scratch = base + 3 * i := by
    simp [d, b, a, s, withOutput, state, Store.addMarks]
  have h₄ := sweep_run d .scratch [.index] (by decide)
  rw [hd] at h₄
  have he : (d.set .scratch 0).addMarks [.index] (base + 3 * i) =
      withOutput s (unitBits base i v) := by
    apply Store.ext
    · rfl
    · simp only [d, b, a, s, withOutput, state, Store.addMarks, Store.rev_set, if_true,
        Bool.false_eq_true, if_false, List.nil_append, unitBits, shift_pin, List.reverse_append,
        List.reverse_replicate, List.append_assoc]
      rw [← List.append_assoc (ones (offset v)) (ones (base + 3 * i)),
        List.replicate_append_replicate, Nat.add_comm (offset v) (base + 3 * i)]
    · funext r
      cases r <;> simp [d, b, a, s, withOutput, state, Store.addMarks]
  rw [he] at h₄
  exact Code.Runs.weaken (Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄))) (by omega)

/-- Process a single pinned cell and advance its index. -/
private def writeAndAdvance (v : Option Bool) (isFramed : Bool) : BlockCode :=
  (writeUnit v).seq (mark ([.index, .index, .index] ++ if isFramed then [.framed] else []))

private theorem writeAndAdvance_run (raw out : Bits) (i f l : ℕ) (v : Option Bool)
    (isFramed : Bool) :
    Run (writeAndAdvance v isFramed) (state base raw out i f l)
      (state base raw ((unitBits base i v).reverse ++ out) (i + 1)
        (f + if isFramed then 1 else 0) l) (4 * base + 12 * i + 5) := by
  let s := withOutput (state base raw out i f l) (unitBits base i v)
  let marks : List Register := [.index, .index, .index] ++ if isFramed then [.framed] else []
  have hw := writeUnit_run base raw out i f l v
  have hm := mark_run s marks
  have hs : s.addMarks marks 1 =
      state base raw ((unitBits base i v).reverse ++ out) (i + 1)
        (f + if isFramed then 1 else 0) l := by
    apply Store.ext <;> try rfl
    funext r
    cases isFramed <;> cases r <;> simp [s, marks, withOutput, state, Store.addMarks] <;> omega
  rw [hs] at hm
  exact Code.Runs.weaken (Code.Runs.seq hw hm) (by omega)

private def framedCell (bit : Bool) : BlockCode := writeAndAdvance (some bit) true

private def framedPair : BlockCode :=
  (framedCell true).seq (.read .raw skip (framedCell false) (framedCell true))

private def framedLoop : BlockCode := .loop .raw true skip framedPair

/-- The marker and data bits of the instance, before its final false. -/
private def payload : Bits → Bits
  | [] => []
  | b :: x => true :: b :: payload x

private theorem frame_eq (x : Bits) : encodeBitsWithEnd x = payload x ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [encodeBitsWithEnd, payload, ih]

private theorem payload_length (x : Bits) : (payload x).length = 2 * x.length := by
  simpa [frame_eq] using CookLevinParameters.prefix_length x

private abbrev framedSlots (bits : Bits) := bits.map (fun bit => some (some bit))
private abbrev framedBits (i : ℕ) (bits : Bits) :=
  encodeFormula (shift base (pinSlots i (framedSlots bits)))

/-- Write adjacent parts of a framed word at their consecutive cell positions. -/
private theorem framedBits_append (i : ℕ) (a b : Bits) :
    framedBits base i (a ++ b) = framedBits base i a ++ framedBits base (i + a.length) b := by
  simp only [framedBits, framedSlots, List.map_append, pinSlots_append, List.length_map,
    shift_append, encode_append]

/-- A one-bit frame fragment writes one unit. -/
private theorem framedBits_single (i : ℕ) (b : Bool) :
    framedBits base i [b] = unitBits base i (some b) := by
  simp [framedBits, framedSlots, pinSlots, shift, unitBits]

private theorem framedPair_run (b : Bool) (raw out : Bits) (i f l : ℕ) :
    Run framedPair (state base (b :: raw) out i f l)
      (state base raw ((framedBits base i [true, b]).reverse ++ out) (i + 2) (f + 2) l)
      (8 * base + 24 * i + 23) := by
  have h₁ := writeAndAdvance_run base (b :: raw) out i f l (some true) true
  have hread (bit : Bool) :
      Run (.read .raw skip (framedCell false) (framedCell true))
        (state base (bit :: raw) ((unitBits base i (some true)).reverse ++ out) (i + 1) (f + 1) l)
        (state base raw ((framedBits base i [true, bit]).reverse ++ out) (i + 2) (f + 2) l)
        (4 * base + 12 * (i + 1) + 5 + 1) := by
    have hr := writeAndAdvance_run base raw ((unitBits base i (some true)).reverse ++ out)
      (i + 1) (f + 1) l (some bit) true
    change Run _ _ (state base raw ((framedBits base i ([true] ++ [bit])).reverse ++ out) _ _ l) _
    rw [framedBits_append, List.reverse_append, List.append_assoc]
    simp only [List.length_singleton, framedBits_single]
    cases bit
    · exact Code.Runs.readFalse rfl (by rw [state_raw]; exact hr)
    · exact Code.Runs.readTrue rfl (by rw [state_raw]; exact hr)
  refine Code.Runs.weaken (Code.Runs.seq h₁ (hread b)) ?_
  omega

/-- Parse the marker/data pairs, consuming exactly the first false marker at the end. -/
private theorem framedLoop_run (x raw out : Bits) (i f l cap : ℕ)
    (hi : i + 2 * x.length ≤ cap) :
    Run framedLoop (state base (payload x ++ false :: raw) out i f l)
      (state base raw ((framedBits base i (payload x)).reverse ++ out)
        (i + 2 * x.length) (f + 2 * x.length) l)
      ((8 * base + 24 * cap + 24) * x.length + 1) := by
  induction x generalizing i f out with
  | nil =>
    have h := Code.Runs.loopStop (k := .raw) (f := (skip : BlockCode)) (a := framedPair)
      (s := (state base (false :: raw) out i f l).stacks) (xs := raw) rfl
    rw [state_raw] at h
    exact h
  | cons b x ih =>
    let o := (framedBits base i [true, b]).reverse ++ out
    have hpair := framedPair_run base b (payload x ++ false :: raw) out i f l
    have hrec := ih o (i + 2) (f + 2) (by simp at hi; omega)
    have hstep : Run framedLoop (state base (payload (b :: x) ++ false :: raw) out i f l)
        (state base raw ((framedBits base (i + 2) (payload x)).reverse ++ o)
          (i + 2 + 2 * x.length) (f + 2 + 2 * x.length) l)
        (8 * base + 24 * i + 23 + ((8 * base + 24 * cap + 24) * x.length + 1) + 1) := by
      exact Code.Runs.loopTrue rfl (by rw [state_raw]; exact hpair) hrec
    have hbits : (framedBits base i (payload (b :: x))).reverse ++ out =
        (framedBits base (i + 2) (payload x)).reverse ++ o := by
      change (framedBits base i ([true, b] ++ payload x)).reverse ++ out = _
      rw [framedBits_append base, List.reverse_append, List.append_assoc]
      rfl
    rw [hbits]
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    rw [show i + (2 * x.length + 2) = i + 2 + 2 * x.length by omega,
      show f + (2 * x.length + 2) = f + 2 + 2 * x.length by omega]
    exact Code.Runs.weaken hstep (by omega)

/-- Emit the framed instance itself, including its false terminator. -/
private theorem framed_run (x raw : Bits) (cap : ℕ) (hcap : 2 * x.length ≤ cap) :
    Run (framedLoop.seq (framedCell false))
      (state base (encodeBitsWithEnd x ++ raw) [] 0 0 0)
      (state base raw (framedBits base 0 (encodeBitsWithEnd x)).reverse
        (encodeBitsWithEnd x).length (encodeBitsWithEnd x).length 0)
      ((8 * base + 24 * cap + 24) * x.length + (4 * base + 12 * (2 * x.length) + 6)) := by
  rw [frame_eq, List.append_assoc, List.singleton_append]
  have hloop := framedLoop_run base x raw [] 0 0 0 cap (by simpa using hcap)
  have hstop := writeAndAdvance_run base raw (framedBits base 0 (payload x)).reverse
    (2 * x.length) (2 * x.length) 0 (some false) true
  simp only [Nat.zero_add, List.append_nil] at hloop
  have hr := Code.Runs.seq hloop hstop
  simp only [List.length_append, payload_length, List.length_singleton, framedBits_append base,
    framedBits_single base, Nat.zero_add, List.reverse_append]
  exact Code.Runs.weaken hr (by omega)

/-- Consume the unary row field and its separator. Row-zero pins are width-local. -/
private def skipRows : BlockCode := .loop .raw true skip skip

private theorem skipRows_run (r : ℕ) (raw out : Bits) (i f l : ℕ) :
    Run skipRows (state base (ones r ++ false :: raw) out i f l)
      (state base raw out i f l) (2 * r + 1) := by
  induction r with
  | zero =>
    have h := Code.Runs.loopStop (k := .raw) (a := skip) (f := skip) (xs := raw)
      (s := (state base (false :: raw) out i f l).stacks) rfl
    rw [state_raw] at h
    exact h
  | succ r ih =>
    have hr : Run skip (state base (ones r ++ false :: raw) out i f l)
        (state base (ones r ++ false :: raw) out i f l) 1 := skip_run _
    have h := Code.Runs.loopTrue (k := .raw) (p := true) (f := skip)
      (s := (state base (true :: (ones r ++ false :: raw)) out i f l).stacks) rfl
      (by rw [state_raw]; exact hr) ih
    exact Code.Runs.weaken h (by omega)

/-- Read the unary width field into the remaining-cell counter. -/
private theorem parseWidth_run (w : ℕ) (raw out : Bits) (i f : ℕ) :
    Run (parse .left) (state base (ones w ++ false :: raw) out i f 0)
      (state base raw out i f w) (2 * w + 1) := by
  convert parse_run (state base (ones w ++ false :: raw) out i f 0) .left w raw rfl using 1
  apply Store.ext <;> try rfl
  funext r
  cases r <;> simp [state]

private def decrement : BlockCode := .read (.count .left) skip skip skip

private theorem decrement_run (raw out : Bits) (i f l : ℕ) :
    Run decrement (state base raw out i f (l + 1)) (state base raw out i f l) 2 := by
  have hs : (state base raw out i f (l + 1)).set .left l = state base raw out i f l := by
    apply Store.ext <;> try rfl
    funext r
    cases r <;> rfl
  exact read_succ rfl (by rw [hs]; exact skip_run _)

private def debitFramed : BlockCode := .loop (.count .framed) true skip decrement

/-- Debit one width mark for every framed instance cell. -/
private theorem debitFramed_run (raw out : Bits) (i f l : ℕ) :
    Run debitFramed (state base raw out i f (l + f)) (state base raw out i 0 l) (3 * f + 1) := by
  induction f with
  | zero =>
    exact Code.Runs.loopEnd (k := .count .framed) (p := true) (a := decrement) (f := skip)
      (s := (state base raw out i 0 l).stacks) rfl
  | succ f ih =>
    let s := state base raw out i (f + 1) (l + f + 1)
    have hs : s.set .framed f = state base raw out i f (l + f + 1) := by
      apply Store.ext <;> try rfl
      funext r
      cases r <;> rfl
    have hdec := decrement_run base raw out i f (l + f)
    have h := Code.Runs.loopTrue (p := true) (f := skip) (k := .count .framed)
      (s := s.stacks) (xs := ones f) rfl (by rw [set_stack_count, hs]; exact hdec) ih
    exact Code.Runs.weaken h (by omega)

private def skipCell : BlockCode := decrement.seq (mark [.index, .index, .index])

private theorem skipCell_run (raw out : Bits) (i l : ℕ) :
    Run skipCell (state base raw out i 0 (l + 1)) (state base raw out (i + 1) 0 l) 3 := by
  have hm := mark_run (state base raw out i 0 l) [.index, .index, .index]
  have he : (state base raw out i 0 l).addMarks [.index, .index, .index] 1 =
      state base raw out (i + 1) 0 l := by
    apply Store.ext <;> try rfl
    funext r
    cases r <;> simp [state, Store.addMarks]
    omega
  rw [he] at hm
  exact Code.Runs.seq (decrement_run base raw out i 0 l) hm

private def debitWitness : BlockCode := .loop .raw true skip skipCell

/-- Debit one more width mark per allowed witness bit, without emitting a unit. -/
private theorem debitWitness_run (out : Bits) (i b l : ℕ) :
    Run debitWitness (state base (ones b) out i 0 (l + b))
      (state base [] out (i + b) 0 l) (4 * b + 1) := by
  induction b generalizing i with
  | zero =>
    exact Code.Runs.loopEnd (k := .raw) (p := true) (a := skipCell) (f := skip)
      (s := (state base [] out i 0 l).stacks) rfl
  | succ b ih =>
    have hd := skipCell_run base (ones b) out i (l + b)
    have h := Code.Runs.loopTrue (p := true) (f := skip) (k := .raw)
      (s := (state base (ones (b + 1)) out i 0 (l + b + 1)).stacks) (xs := ones b) rfl
      (by rw [state_raw]; exact hd) (ih (i + 1))
    rw [show i + (b + 1) = i + 1 + b by omega]
    exact Code.Runs.weaken h (by omega)

private def padCells : BlockCode := .loop (.count .left) true skip (writeAndAdvance none false)

private abbrev padBits (i l : ℕ) :=
  encodeFormula (shift base (pinSlots i (List.replicate l (some none))))

/-- Emit one empty-cell unit at each remaining location. -/
private theorem padCells_run (raw out : Bits) (i l cap : ℕ) (hcap : i + l ≤ cap) :
    Run padCells (state base raw out i 0 l)
      (state base raw ((padBits base i l).reverse ++ out) (i + l) 0 0)
      ((4 * base + 12 * cap + 6) * l + 1) := by
  induction l generalizing i out with
  | zero =>
    exact Code.Runs.loopEnd (k := .count .left) (p := true) (a := writeAndAdvance none false)
      (f := skip) (s := (state base raw out i 0 0).stacks) rfl
  | succ l ih =>
    let s := state base raw out i 0 (l + 1)
    have hs : s.set .left l = state base raw out i 0 l := by
      apply Store.ext <;> try rfl
      funext r
      cases r <;> rfl
    let o := (unitBits base i none).reverse ++ out
    have hrec := ih o (i + 1) (by omega)
    have hd := writeAndAdvance_run base raw out i 0 l none false
    have h := Code.Runs.loopTrue (p := true) (f := skip) (k := .count .left)
      (s := s.stacks) (xs := ones l) rfl (by rw [set_stack_count, hs]; exact hd) hrec
    have ho : (padBits base i (l + 1)).reverse ++ out = (padBits base (i + 1) l).reverse ++ o := by
      simp [padBits, List.replicate_succ, pinSlots, shift_append, encode_append,
        List.reverse_append, o, List.append_assoc]
    rw [ho, show i + (l + 1) = i + 1 + l by omega]
    exact Code.Runs.weaken h (by rw [Nat.mul_succ]; omega)

/-- Clear the index and reverse the completed clause stream onto the output stack. -/
private def finish : BlockCode := (sweep .index []).seq drain

private theorem finish_run (out : Bits) (i : ℕ) :
    Run finish (state base [] out i 0 0) (state 0 out.reverse [] 0 0 0)
      (2 * base + 6 * i + 2 * out.length + 2) := by
  have hc := clear_run (state base [] out i 0 0) .index
  have hs : (state base [] out i 0 0).set .index 0 = state 0 [] out 0 0 0 := by
    apply Store.ext <;> try rfl
    funext r
    cases r <;> rfl
  rw [hs] at hc
  have hd : Run drain (state 0 [] out 0 0 0) (state 0 out.reverse [] 0 0 0)
      (2 * out.length + 1) := by
    simpa [state] using drain_run (state 0 [] out 0 0 0)
  exact Code.Runs.weaken (Code.Runs.seq hc hd) (by simp [state]; omega)

/-- Each slot writes at most one unit, of length at most the seed plus three times the cap + 6. -/
private theorem slots_size (i cap : ℕ) (cells : List (Option (Option Bool)))
    (hcap : i + cells.length ≤ cap) :
    (encodeFormula (shift base (pinSlots i cells))).length ≤
      cells.length * (base + 3 * cap + 6) := by
  induction cells generalizing i with
  | nil => simp [pinSlots, shift, encodeFormula]
  | cons v cells ih =>
    have ht := ih (i + 1) (by simp at hcap; omega)
    cases v with
    | none =>
      change _ ≤ (cells.length + 1) * (base + 3 * cap + 6)
      rw [Nat.add_mul, Nat.one_mul]
      exact ht.trans (Nat.le_add_right ..)
    | some v =>
      have hv := pin_length base i v
      unfold unitBits at hv
      simp only [pinSlots, shift_append, encode_append, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      change i + (cells.length + 1) ≤ cap at hcap
      omega

end

/-- Input domain for the initial writer. The parameter stage always provides enough width. -/
structure Input where
  instanceBits : Bits
  steps : ℕ
  width : ℕ
  witness : ℕ
  room : (encodeBitsWithEnd instanceBits).length + witness ≤ width

/-- Use the exact byte-for-byte framing of the parameter machine. -/
def encodeInput (x : Input) : Bits :=
  encodeDimensions x.instanceBits (x.steps + 1) x.width x.witness

/-- The initial pin stream for a valid encoded input. -/
def output (x : Input) : Bits := pinsBits x.instanceBits x.width x.witness

private def writeCode (rows : BlockCode) : BlockCode :=
  (framedLoop.seq (framedCell false)).seq <|
    rows.seq <| (parse .left).seq <|
      debitFramed.seq <| debitWitness.seq <| padCells.seq finish

private def code : BlockCode := writeCode skipRows

open Polynomial in
/-- The bound counts compiled TM2 transitions, including the halt. -/
noncomputable def pinTime : Polynomial ℕ := 100 * (X + 1) ^ 2

/-- Evaluate the quadratic clock at the structured input length. -/
private theorem pinTime_eval (L : ℕ) : pinTime.eval L = 100 * (L + 1) ^ 2 := by simp [pinTime]

/-- The writer starts with the seed on its index stack and leaves every work stack empty. -/
private theorem writeCode_run (base w b L : ℕ) (x fields : Bits) (rows : BlockCode) (c : ℕ)
    (room : (encodeBitsWithEnd x).length + b ≤ w) (hbase : base ≤ L) (hwL : w ≤ L)
    (hc : c ≤ 2 * L + 1)
    (hrows : let f := (encodeBitsWithEnd x).length
      let out := (framedBits base 0 (encodeBitsWithEnd x)).reverse
      Run rows (state base fields out f f 0)
        (state base (ones w ++ false :: ones b) out f f 0) c) :
    Run (writeCode rows) (state base (encodeBitsWithEnd x ++ fields) [] 0 0 0)
      (state 0 (encodeFormula (shift base (pinSlots 0 (slots x w b)))) [] 0 0 0)
      (80 * (L + 1) ^ 2) := by
  let f := (encodeBitsWithEnd x).length
  let k := w - f - b
  let out := (framedBits base 0 (encodeBitsWithEnd x)).reverse
  let total := (encodeFormula (shift base (pinSlots 0 (slots x w b)))).reverse
  have hf : f = 2 * x.length + 1 := CookLevinParameters.prefix_length x
  have hw : w = k + b + f := by dsimp [k]; change f + b ≤ w at room; omega
  have hsize : (slots x w b).length = w := by
    simp only [slots, List.length_append, List.length_map, List.length_replicate]
    change f + b + k = w
    omega
  have htotal : (padBits base (f + b) k).reverse ++ out = total := by
    simp only [total, slots, pinSlots_append, pinSlots_free, shift_append,
      List.append_nil, List.length_append, List.length_map, List.length_replicate,
      Nat.zero_add, encode_append, List.reverse_append, out]
    rfl
  have ha := framed_run base x fields w (by omega)
  have hwidth := parseWidth_run base w (ones b) out f f
  have hfr := debitFramed_run base (ones b) out f f (k + b)
  have hwi := debitWitness_run base out f b k
  have hp := padCells_run base [] out (f + b) k w (by omega)
  have hfinish := finish_run base total w
  rw [← hw] at hfr
  rw [htotal, show f + b + k = w by omega] at hp
  rw [show total.reverse = _ from List.reverse_reverse _] at hfinish
  refine Code.Runs.weaken
    (Code.Runs.seq ha (Code.Runs.seq hrows (Code.Runs.seq hwidth
      (Code.Runs.seq hfr (Code.Runs.seq hwi (Code.Runs.seq hp hfinish)))))) ?_
  have hb : (8 * base + 24 * w + 24) * x.length ≤ (32 * L + 24) * L :=
    Nat.mul_le_mul (by omega) (by omega)
  have hk : (4 * base + 12 * w + 6) * k ≤ (16 * L + 6) * L :=
    Nat.mul_le_mul (by omega) (by omega)
  have ho : total.length ≤ L * (4 * L + 6) := by
    have h := slots_size base 0 w (slots x w b) (by simp [hsize])
    rw [hsize] at h
    simpa only [total, List.length_reverse] using
      h.trans (Nat.mul_le_mul (by omega) (by omega))
  have hxL : x.length ≤ L := by omega
  have hfL : f ≤ L := by omega
  have hcapL : b ≤ L := by omega
  nlinarith only [hb, hk, ho, hbase, hwL, hxL, hfL, hcapL, hc]

private theorem code_run (d : Input) :
    Run code (state 0 (encodeInput d) [] 0 0 0) (state 0 (output d) [] 0 0 0)
      (pinTime.eval (encodeInput d).length - 1) := by
  obtain ⟨x, n, w, b, room⟩ := d
  let L := (encodeInput ⟨x, n, w, b, room⟩).length
  let raw := ones w ++ false :: ones b
  have hL : L = 2 * x.length + 3 + (n + 1) + w + b :=
    CookLevinParameters.encodeDimensions_length x (n + 1) w b
  have hstart : encodeInput ⟨x, n, w, b, room⟩ =
      encodeBitsWithEnd x ++ (ones (n + 1) ++ false :: raw) := by
    simp [encodeInput, encodeDimensions, raw, List.append_assoc]
  have hr := writeCode_run 0 w b L x _ skipRows (2 * (n + 1) + 1) room
    (Nat.zero_le _) (by omega) (by omega) (skipRows_run 0 (n + 1) raw _ _ _ _)
  rw [← hstart, shift_zero] at hr
  refine Code.Runs.weaken hr (Nat.le_sub_one_of_lt ?_)
  change _ < pinTime.eval L
  rw [pinTime_eval]
  nlinarith

/-- The abstract block compiles to a finite TM2 with Boolean input and output. -/
noncomputable abbrev machine : FinTM2 := Code.machine code (.raw : Key Register)

private theorem state_io (x : Bits) : (state 0 x [] 0 0 0).stacks = Code.io .raw x := by
  funext k
  cases k with
  | count r => cases r <;> rfl
  | _ => rfl

/-- Compile a clean-stack block run, accounting for its final halt transition. -/
private noncomputable def runCode (c : BlockCode) (raw out : Bits)
    (hr : Run c (state 0 raw [] 0 0 0) (state 0 out [] 0 0 0) (pinTime.eval raw.length - 1)) :
    TM2OutputsInTime (Code.machine c (.raw : Key Register)) raw (some out)
      (pinTime.eval raw.length) := by
  change Code.Runs c _ _ _ at hr
  rw [state_io, state_io] at hr
  have run := (Code.Runs.outputs hr).some
  rwa [Nat.sub_add_cancel (show 0 < pinTime.eval raw.length by simp [pinTime])] at run

/-- A run on a valid parameter word halts with the exact concrete pin bit stream. -/
noncomputable def run_input (d : Input) :
    TM2OutputsInTime machine (encodeInput d) (some (output d))
      (pinTime.eval (encodeInput d).length) := runCode code _ _ (code_run d)

/-- The machine packaged in Mathlib's polynomial-time format. -/
noncomputable def pinsMachine : TM2ComputableInPolyTime encodeInput id output where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := pinTime
  outputsFun d := by
    erw [List.map_id, List.map_id]
    exact run_input d

/-- Cook–Levin parameters satisfy the writer's room condition. -/
noncomputable def parameters (p b : Polynomial ℕ) (B : ℕ) (x : Bits) : Input where
  instanceBits := x
  steps := (stepLimit p b).eval x.length
  width := (stackWidth p b B).eval x.length
  witness := b.eval x.length
  room := by
    simp [CookLevinParameters.stackWidth, CookLevinParameters.inputCap,
      CookLevinParameters.prefix_length, Polynomial.eval_add]

/-- Connect the writer to the literal word produced by the parameter stage. -/
theorem encodeInput_parameters (p b : Polynomial ℕ) (B : ℕ) (x : Bits) :
    encodeInput (parameters p b B x) = parameterWord p b B x := by
  simp [encodeInput, parameters, parameterWord, rowCount]

/-- The framed instance, unary seed, unary width and unary witness cap. -/
structure SeededInput where
  instanceBits : Bits
  seed : ℕ
  width : ℕ
  witness : ℕ
  room : (encodeBitsWithEnd instanceBits).length + witness ≤ width

/-- The seeded writer uses the first unary field for its seed in place of the row count. -/
def encodeSeeded (d : SeededInput) : Bits :=
  encodeDimensions d.instanceBits d.seed d.width d.witness

/-- The same units in the same order, with the seed added to each literal index. -/
def outputSeeded (d : SeededInput) : Bits :=
  encodeFormula (shift d.seed (pinSlots 0 (slots d.instanceBits d.width d.witness)))

private def savePair : BlockCode := .read .raw skip (emit [true, false]) (emit [true, true])

private def savePayload : BlockCode := .loop .raw true skip savePair

private def saveFrame : BlockCode := savePayload.seq (emit [false])

/-- Buffer the instance frame while leaving the seed and the two other fields on the input. -/
private theorem savePayload_run (x raw out : Bits) :
    Run savePayload (state 0 (payload x ++ false :: raw) out 0 0 0)
      (state 0 raw ((payload x).reverse ++ out) 0 0 0) (3 * x.length + 1) := by
  induction x generalizing out with
  | nil =>
    have h := Code.Runs.loopStop (k := .raw) (f := (skip : BlockCode)) (a := savePair)
      (s := (state 0 (false :: raw) out 0 0 0).stacks) (xs := raw) rfl
    rw [state_raw] at h
    exact h
  | cons bit x ih =>
    let tail := payload x ++ false :: raw
    let saved := bit :: true :: out
    have hpair : Run savePair (state 0 (bit :: tail) out 0 0 0)
        (state 0 tail saved 0 0 0) 2 := by
      cases bit
      · exact Code.Runs.readFalse rfl (by rw [state_raw]; exact emit_run _ [true, false])
      · exact Code.Runs.readTrue rfl (by rw [state_raw]; exact emit_run _ [true, true])
    have hr := Code.Runs.loopTrue (k := .raw) (p := true) (f := (skip : BlockCode))
      (s := (state 0 (true :: bit :: tail) out 0 0 0).stacks) rfl
      (by rw [state_raw]; exact hpair) (ih saved)
    refine Code.Runs.weaken ?_ (show 2 + (3 * x.length + 1) + 1 ≤
      3 * (bit :: x).length + 1 by simp; omega)
    simpa [savePayload, payload, List.reverse_cons, List.append_assoc, saved, tail] using hr

/-- Store the complete frame in reverse, including its false terminator. -/
private theorem saveFrame_run (x raw out : Bits) :
    Run saveFrame (state 0 (encodeBitsWithEnd x ++ raw) out 0 0 0)
      (state 0 raw ((encodeBitsWithEnd x).reverse ++ out) 0 0 0) (3 * x.length + 2) := by
  rw [frame_eq, List.append_assoc, List.singleton_append, List.reverse_append, List.append_assoc]
  have h := Code.Runs.seq (savePayload_run x raw out)
    (emit_run (state 0 raw ((payload x).reverse ++ out) 0 0 0) [false])
  exact Code.Runs.weaken h (by omega)

private def prepareSeeded : BlockCode := saveFrame.seq ((parse .index).seq drain)

/-- Load the seed, then put the unchanged frame back before the width and witness fields. -/
private theorem prepareSeeded_run (x raw : Bits) (base : ℕ) :
    Run prepareSeeded (state 0 (encodeBitsWithEnd x ++ (ones base ++ false :: raw)) [] 0 0 0)
      (state base (encodeBitsWithEnd x ++ raw) [] 0 0 0) (7 * x.length + 2 * base + 6) := by
  let out := (encodeBitsWithEnd x).reverse
  have hsave := saveFrame_run x (ones base ++ false :: raw) []
  rw [List.append_nil] at hsave
  have hparse : Run (parse .index) (state 0 (ones base ++ false :: raw) out 0 0 0)
      (state base raw out 0 0 0) (2 * base + 1) := by
    convert parse_run (state 0 (ones base ++ false :: raw) out 0 0 0) .index base raw rfl using 1
    apply Store.ext <;> try rfl
    funext r
    cases r <;> simp [state]
  have hrestore : Run drain (state base raw out 0 0 0)
      (state base (encodeBitsWithEnd x ++ raw) [] 0 0 0) (2 * (2 * x.length + 1) + 1) := by
    simpa [state, out, CookLevinParameters.prefix_length] using drain_run (state base raw out 0 0 0)
  exact Code.Runs.weaken (Code.Runs.seq hsave (Code.Runs.seq hparse hrestore)) (by omega)

private def seededCode : BlockCode := prepareSeeded.seq (writeCode skip)

/-- Preparing the seed and writing all units fit within the quadratic structured-input clock. -/
private theorem seededCode_run (d : SeededInput) :
    Run seededCode (state 0 (encodeSeeded d) [] 0 0 0) (state 0 (outputSeeded d) [] 0 0 0)
      (pinTime.eval (encodeSeeded d).length - 1) := by
  obtain ⟨x, base, w, b, room⟩ := d
  let L := (encodeSeeded ⟨x, base, w, b, room⟩).length
  let raw := ones w ++ false :: ones b
  have hL : L = 2 * x.length + 3 + base + w + b :=
    CookLevinParameters.encodeDimensions_length x base w b
  have hstart : encodeSeeded ⟨x, base, w, b, room⟩ =
      encodeBitsWithEnd x ++ (ones base ++ false :: raw) := by
    simp [encodeSeeded, encodeDimensions, raw, List.append_assoc]
  have hr := writeCode_run base w b L x raw skip 1 room (by omega) (by omega)
    (by omega) (skip_run _)
  have hprep := prepareSeeded_run x raw base
  rw [← hstart] at hprep
  refine Code.Runs.weaken (Code.Runs.seq hprep hr) (Nat.le_sub_one_of_lt ?_)
  change _ < pinTime.eval L
  rw [pinTime_eval]
  have hprepL : 7 * x.length + 2 * base + 6 ≤ 10 * (L + 1) := by omega
  nlinarith only [hprepL]

/-- The seeded writer is a finite TM2 over the same Boolean stack alphabet. -/
noncomputable abbrev seededMachine : FinTM2 := Code.machine seededCode (.raw : Key Register)

/-- The seeded writer halts at the exact `haltList` configuration in quadratic time. -/
noncomputable def run_seeded (d : SeededInput) :
    TM2OutputsInTime seededMachine (encodeSeeded d) (some (outputSeeded d))
      (pinTime.eval (encodeSeeded d).length) := runCode seededCode _ _ (seededCode_run d)

/-- The exact structured-input writer in Mathlib's polynomial-time format. -/
noncomputable def seededPinsMachine : TM2ComputableInPolyTime encodeSeeded id outputSeeded where
  tm := seededMachine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := pinTime
  outputsFun d := by
    erw [List.map_id, List.map_id]
    exact run_seeded d

/-- Reuse the canonical width and witness cap and evaluate the unary seed polynomial. -/
noncomputable def seededParameters (p b s : Polynomial ℕ) (B : ℕ) (x : Bits) : SeededInput :=
  let d := parameters p b B x
  ⟨x, s.eval x.length, d.width, d.witness, d.room⟩

/-- Run the checked parameter transducer with the seed in its first unary field. -/
noncomputable def seededParameterMachine (p b s : Polynomial ℕ) (B : ℕ) :
    TM2ComputableInPolyTime id encodeSeeded (seededParameters p b s B) where
  tm := CookLevinParameters.polynomialMachine s (stackWidth p b B) b
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := CookLevinParameters.runtime s (stackWidth p b B) b
  outputsFun x := by
    simpa [encodeSeeded, seededParameters, parameters] using
      CookLevinParameters.run_polynomials s (stackWidth p b B) b x

/-- The raw instance alone suffices to emit the exact pins for a fixed seed polynomial. -/
noncomputable def rawSeededPinsMachine (p b s : Polynomial ℕ) (B : ℕ) :
    TM2ComputableInPolyTime id id (fun x => outputSeeded (seededParameters p b s B x)) :=
  OMA.S_opg_p_vs_np.compose (g := outputSeeded)
    (seededParameterMachine p b s B) seededPinsMachine

#print axioms run_seeded
#print axioms seededPinsMachine
#print axioms rawSeededPinsMachine

/-- The exact parameter word is sufficient to run the writer at its quadratic bound. -/
noncomputable def run_parameterWord (p b : Polynomial ℕ) (B : ℕ) (x : Bits) :
    TM2OutputsInTime machine (parameterWord p b B x) (some (output (parameters p b B x)))
      (pinTime.eval (parameterWord p b B x).length) := by
  simpa only [encodeInput_parameters] using run_input (parameters p b B x)

/-- The emitted bits and the ordered decoding equality hold at the verifier's exact parameters. -/
theorem run_exact_initial_pins {R : Bits × Bits → Bool}
    (M : TM2ComputableInPolyTime encodeBitPair encodeBool R) (b : Polynomial ℕ) (x : Bits) :
    let B := TM2Multistack.machineBudget M.tm
    let d := parameters M.time b B x
    let word := parameterWord M.time b B x
    Nonempty (TM2OutputsInTime machine word (some (output d)) (pinTime.eval word.length)) ∧
      (pinSlots 0 (slots x d.width d.witness)).map
        (List.map fun l => (decodeAtom M d.steps d.width l.index, l.polarity)) =
        originalPins M d.steps d.width x d.witness := by
  exact ⟨⟨run_parameterWord _ _ _ _⟩, pinSlots_eq_original M _ _ _ _ (parameters _ _ _ x).room⟩

#print axioms pinsMachine
#print axioms run_parameterWord
#print axioms run_exact_initial_pins

end OMA.S_opg_p_vs_np.InitialEmitter
