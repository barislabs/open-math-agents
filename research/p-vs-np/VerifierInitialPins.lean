import InitialPinMachine
import VerifierSharedPins

/-!
# The raw initial-pin writer in the shared verifier numbering

AI agents by Baris Ari

The final accepting units reserve the first `2 + keyCount * width` indices. A
canonical verifier takes at least one transition from `initList` to `haltList`,
so the initial pins start immediately after that range. Evaluate this offset
as a polynomial in the raw instance length and pass it to the seeded writer.
-/

namespace OMA.S_opg_p_vs_np.InitialEmitter

open CnfSat Computability Turing Polynomial CookLevinParameters FinalEmitter
open TM2Tableau TM2FiniteAlphabet

attribute [local instance] FinTM2.kDecidableEq

variable {R : Bits × Bits → Bool} (M : TM2ComputableInPolyTime encodeBitPair encodeBool R)

/-- The verifier clock covers at least one transition, already on the empty witness. -/
theorem stepLimit_pos (b : Polynomial ℕ) (x : Bits) :
    0 < (stepLimit M.time b).eval x.length := by
  let run := M.outputsFun (x, [])
  refine lt_of_lt_of_le ?_ (run.steps_le_m.trans (verifier_time_le M b x [] (Nat.zero_le _)))
  apply Nat.pos_of_ne_zero
  intro hz
  have h := run.evals_in_steps
  simp only [hz, Function.iterate_zero, id_eq, Option.map_some] at h
  exact Option.some_ne_none M.tm.main (congrArg TM2.Cfg.l (Option.some.inj h))

variable (A : SharedAlphabet M) [DecidableEq M.tm.Λ] [DecidableEq M.tm.σ]
  [∀ k, DecidableEq (↥(verifierAlphabet M k))]

private noncomputable abbrev width (b : Polynomial ℕ) :=
  stackWidth M.time b (TM2Multistack.machineBudget M.tm)

private noncomputable abbrev seed (b : Polynomial ℕ) := 2 + C A.keys.length * width M b

/-- The exact ordered initial units, numbered by the shared verifier's atom lookup. -/
noncomputable def sharedInitialPinsBits (b : Polynomial ℕ) (x : Bits) : Bits :=
  let n := (stepLimit M.time b).eval x.length
  let w := (width M b).eval x.length
  encodeFormula (number (sharedVerifierIndex M A) (originalPins M n w x (b.eval x.length)))

/-- On the canonical verifier dimensions, the seeded output is exactly the shared pin stream. -/
theorem outputSeeded_eq_shared (b : Polynomial ℕ) (x : Bits) :
    outputSeeded (seededParameters M.time b (seed M A b) (TM2Multistack.machineBudget M.tm) x) =
      sharedInitialPinsBits M A b x := by
  let d := seededParameters M.time b (seed M A b) (TM2Multistack.machineBudget M.tm) x
  apply congrArg encodeFormula
  change shift d.seed (pinSlots 0 (slots x d.width d.witness)) = _
  rw [show d.seed = 2 + A.keys.length * d.width by simp [d, seededParameters, parameters]]
  exact number_shared_initialPins_add M A (stepLimit_pos M b x) x d.witness d.room

/-- From the raw bitstring, a polynomial-time FinTM2 halts with exactly the shared initial units. -/
noncomputable def rawSharedPinsMachine (b : Polynomial ℕ) :
    TM2ComputableInPolyTime id id (sharedInitialPinsBits M A b) :=
  let c := rawSeededPinsMachine M.time b (seed M A b) (TM2Multistack.machineBudget M.tm)
  { c with outputsFun := fun x => outputSeeded_eq_shared M A b x ▸ c.outputsFun x }

#print axioms stepLimit_pos
#print axioms outputSeeded_eq_shared
#print axioms rawSharedPinsMachine

end OMA.S_opg_p_vs_np.InitialEmitter
