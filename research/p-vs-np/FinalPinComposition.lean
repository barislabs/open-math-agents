import ManyOneReductions
import ParameterMachine
import VerifierFinalPins

/-!
# Cook–Levin final-row output from raw verifier input

AI agents by Baris Ari

Read the frame one pair at a time, discard the row count, copy the width and
discard the witness cap. Restore the terminated width to the standard stack
before running the existing final-pin emitter.
-/

namespace OMA.S_opg_p_vs_np.FinalEmitter

open CnfSat Computability Function Polynomial Turing
open CookLevinParameters CookLevinVerifierCnf
open TM2Tableau TM2Tableau.RowWriter TM2Tableau.RowWriter.Unary

noncomputable section

/-- Unrestricted dimension words, including empty instances and zero fields. -/
structure ParameterInput where
  instanceBits : Bits
  rows : ℕ
  width : ℕ
  witness : ℕ

/-- The parser expects the exact encoding emitted by the parameter stage. -/
def encodeParameterInput (d : ParameterInput) : Bits :=
  encodeDimensions d.instanceBits d.rows d.width d.witness

private abbrev WidthCode := Block Empty

private def state (raw rev : Bits) : Store Empty := ⟨raw, rev, Empty.elim⟩

/-- An empty reverse buffer gives a standard input or output stack configuration. -/
private theorem state_io (raw : Bits) : (state raw []).stacks = Code.io .raw raw := by
  funext k
  cases k with
  | raw | rev => rfl
  | count c => exact c.elim

private def discardBit : WidthCode := .read .raw skip skip skip

/-- Ignore the payload bit after a true frame marker, regardless of its value. -/
private theorem discardBit_run (b : Bool) (raw rev : Bits) :
    Run discardBit (state (b :: raw) rev) (state raw rev) 2 := by
  cases b
  · exact Code.Runs.readFalse (xs := raw) rfl (by rw [set_stack_raw]; exact Code.Runs.put)
  · exact Code.Runs.readTrue (xs := raw) rfl (by rw [set_stack_raw]; exact Code.Runs.put)

/-- Popping a field separator changes only the raw stack. -/
private theorem stop_run (body : WidthCode) (raw rev : Bits) :
    Run (.loop .raw true skip body) (state (false :: raw) rev) (state raw rev) 1 := by
  simpa only [Run, set_stack_raw, state] using Code.Runs.loopStop (k := .raw) (f := skip)
    (a := body) (s := (state (false :: raw) rev).stacks) (xs := raw) rfl

private def skipFrame : WidthCode := .loop .raw true skip discardBit

/-- Skip an entire canonical frame, stopping at its separate false marker. -/
private theorem skipFrame_run (x raw rev : Bits) :
    Run skipFrame (state (encodeBitsWithEnd x ++ raw) rev) (state raw rev)
      (3 * x.length + 1) := by
  induction x with
  | nil => exact stop_run _ raw rev
  | cons b x ih =>
    refine Code.Runs.weaken (Code.Runs.loopTrue (xs := b :: (encodeBitsWithEnd x ++ raw))
      rfl (by rw [set_stack_raw]; exact discardBit_run b _ rev) ih) ?_
    simp; omega

private def copied (copy : Bool) (n : ℕ) : Bits := if copy then ones n else []

private def unaryLoop (copy : Bool) : WidthCode := .loop .raw true skip (emit (copied copy 1))

/-- Consume a unary field at its delimiter or the end of the stack. -/
private theorem unaryLoop_run (copy : Bool) (n : ℕ) (rest : Option Bits) (rev : Bits) :
    Run (unaryLoop copy) (state (ones n ++ rest.elim [] (false :: ·)) rev)
      (state (rest.getD []) (copied copy n ++ rev)) (2 * n + 1) := by
  induction n generalizing rev with
  | zero =>
    rw [show copied copy 0 = [] by cases copy <;> rfl, List.nil_append]
    cases rest with
    | none => exact Code.Runs.loopEnd rfl
    | some xs => exact stop_run _ xs rev
  | succ n ih =>
    let rev' := copied copy 1 ++ rev
    have step (raw : Bits) : Run (emit (copied copy 1)) (state raw rev) (state raw rev') 1 := by
      cases copy <;> exact emit_run _ _
    have hs : copied copy n ++ rev' = copied copy (n + 1) ++ rev := by
      cases copy <;> simp [copied, rev', List.replicate_add, List.append_assoc]
    rw [← hs]
    refine Code.Runs.weaken (Code.Runs.loopTrue (xs := ones n ++ rest.elim [] (false :: ·))
      rfl (by rw [set_stack_raw]; exact step _) (ih rev')) ?_
    omega

private def widthCode : WidthCode :=
  skipFrame.seq <| (unaryLoop false).seq <| (unaryLoop true).seq <|
    (unaryLoop false).seq <| (Code.put [(.raw, false)]).seq drain

/-- After parsing, only the terminated width remains on the raw stack. -/
private theorem widthCode_run (d : ParameterInput) :
    Run widthCode (state (encodeParameterInput d) []) (state (encodeWidth d.width) [])
      (3 * d.instanceBits.length + 2 * d.rows + 4 * d.width + 2 * d.witness + 6) := by
  let witness := ones d.witness
  let width := ones d.width
  have frame := skipFrame_run d.instanceBits
    (ones d.rows ++ false :: (width ++ false :: witness)) []
  have rows := unaryLoop_run false d.rows (some (width ++ false :: witness)) []
  have w := unaryLoop_run true d.width (some witness) []
  have b := unaryLoop_run false d.witness none width
  simp [copied] at rows w b
  have sep : Run (.put [(.raw, false)]) (state [] width) (state [false] width) 1 := by
    simpa only [Run, Code.pushes, set_stack_raw, state, Store.stacks] using
      Code.Runs.put (bs := [(.raw, false)]) (s := (state [] width).stacks)
  have finish : Run drain (state [false] width) (state (encodeWidth d.width) [])
      (2 * d.width + 1) := by
    simpa [width, state, encodeWidth] using drain_run (state [false] width)
  have joined := Code.Runs.seq frame (Code.Runs.seq rows (Code.Runs.seq w
    (Code.Runs.seq b (Code.Runs.seq sep finish))))
  simp only [widthCode, encodeParameterInput, encodeDimensions, List.append_assoc,
    List.singleton_append]
  exact Code.Runs.weaken joined (by omega)

/-- Four times the parameter word length pays for parsing and the halt. -/
def widthTime : Polynomial ℕ := 4 * X

/-- The parser halts with just the exact terminated width on its output stack. -/
def run_parameter_width (d : ParameterInput) :
    TM2OutputsInTime (Code.machine widthCode .raw) (encodeParameterInput d)
      (some (encodeWidth d.width)) (widthTime.eval (encodeParameterInput d).length) := by
  have h := widthCode_run d
  simp only [Run, state_io] at h
  let r := Classical.choice h.outputs
  refine ⟨r.toEvalsTo, r.steps_le_m.trans ?_⟩
  simp [widthTime, encodeParameterInput, encodeDimensions_length]
  omega

/-- The identity alphabet equivalences preserve the literal stack words. -/
private theorem map_id_run (T : FinTM2) (x : List (T.Γ T.k₀)) (y : List (T.Γ T.k₁)) (t : ℕ) :
    TM2OutputsInTime T (x.map id) (some (y.map id)) t = TM2OutputsInTime T x (some y) t := by
  rw [List.map_id, List.map_id]

/-- A polynomial-time width extractor on all valid input encodings. -/
def widthMachine :
    TM2ComputableInPolyTime encodeParameterInput encodeWidth ParameterInput.width where
  tm := Code.machine widthCode .raw
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := widthTime
  outputsFun d := (map_id_run _ _ _ _).mpr (run_parameter_width d)

/-- A false payload and three zero fields produce exactly the width terminator. -/
def run_false_zero_fields :
    TM2OutputsInTime widthMachine.tm [true, false, false, false, false]
      (some [false]) (widthTime.eval 5) :=
  run_parameter_width ⟨[false], 0, 0, 0⟩

variable {R : Bits × Bits → Bool}
variable (M : TM2ComputableInPolyTime encodeBitPair encodeBool R) (b : Polynomial ℕ)

private abbrev widthPolynomial : Polynomial ℕ :=
  stackWidth M.time b (TM2Multistack.machineBudget M.tm)

private def fields (x : Bits) : ParameterInput :=
  ⟨x, (rowCount M.time b).eval x.length, (widthPolynomial M b).eval x.length, b.eval x.length⟩

/-- Give the existing parameter transducer its structured output type. -/
private def fieldMachine : TM2ComputableInPolyTime id encodeParameterInput (fields M b) :=
  let P := CookLevinParameters.computes M b
  ⟨P.toTM2ComputableAux, P.time, P.outputsFun⟩

/-- Ordered final-row clauses in the renumbered canonical verifier encoding. -/
def verifierFinalBits (x : Bits) : Bits :=
  encodeFormula (number (verifierIndex M)
    (finalClauses M ((stepLimit M.time b).eval x.length) ((widthPolynomial M b).eval x.length)))

/-- The exact bits agree with the final pin writer's consecutive units. -/
theorem verifierFinalBits_eq_pins (x : Bits) :
    verifierFinalBits M b x =
      pinsBits (encoderAlphabet M).keys.length ((widthPolynomial M b).eval x.length) := by
  rw [verifierFinalBits, finalClauses_numbered, pinsBits]

private def stagedMachine :=
  compose (compose (fieldMachine M b) widthMachine)
    (pinsMachine (encoderAlphabet M).keys.length)

/-- The checked parameter, extraction and emission stages give a raw-input computation. -/
def verifierFinalMachine : TM2ComputableInPolyTime id id (verifierFinalBits M b) where
  toTM2ComputableAux := (stagedMachine M b).toTM2ComputableAux
  time := (stagedMachine M b).time
  outputsFun x := by
    rw [verifierFinalBits_eq_pins]
    exact (stagedMachine M b).outputsFun x

/-- The finite TM2 reaches `haltList` from raw bits with the exact Boolean output. -/
def run_verifier_final_from_raw (x : Bits) :
    let F := verifierFinalMachine M b
    TM2OutputsInTime F.tm x (some (verifierFinalBits M b x)) (F.time.eval x.length) :=
  (map_id_run _ _ _ _).mp ((verifierFinalMachine M b).outputsFun x)

/-- The emitted bits are the final ordered suffix of the existing renumbered verifier CNF. -/
theorem renumbered_eq_append_verifierFinalBits (x : Bits) :
    ∃ earlier, renumbered M b x = earlier ++ verifierFinalBits M b x := by
  rw [verifierFinalBits_eq_pins]
  exact renumbered_eq_append M b x

#print axioms run_parameter_width
#print axioms widthMachine
#print axioms run_false_zero_fields
#print axioms verifierFinalBits_eq_pins
#print axioms verifierFinalMachine
#print axioms run_verifier_final_from_raw
#print axioms renumbered_eq_append_verifierFinalBits

end
end OMA.S_opg_p_vs_np.FinalEmitter

