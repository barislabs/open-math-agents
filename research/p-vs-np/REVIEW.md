# Final review and verification

The statement review compared the bit-pair framing, P and NP definitions, and the
fixed-length reduction with the pinned upstream sources listed in [README.md](README.md).
The SAT and 3-SAT checks use the exact raw languages, including malformed inputs.
The Cook–Levin correctness theorem and bit-length theorem concern the same encoder.
The emitter obligations and the hardness hypothesis are recorded separately in the
[theorem index](THEOREMS.md) and [open obligations](README.md#open-obligations).

## Proof review

- The first integrated build caught older snapshots of the guarded emitter, initial
  pin correspondence and NP closure under union and intersection. Updated source
  versions were checked together to establish the verified baseline.
- With the verified baseline saved, the final review tested shorter proofs in scratch.
  `UpstreamBridge.discharge_H1` now transports the NP membership proof explicitly across
  the equality of the classes. `satThree_mem_PClass_iff_eq_of_sat_hard` uses the same
  transport for the reverse implication. Both selected proofs passed with their
  original theorem statements and axiom dependencies.
- The initial-pin TM2 was checked as a separate addition. The selected certificate
  proof explicitly rewrites the identity input and output alphabet maps and then
  applies the existing run bound. Its output uses the writer's concrete numbering.

## Pinned check

The verification ran on Windows with Lean `4.33.1` at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. The transitive dependency checkouts
matched [lake-manifest.json](lake-manifest.json). The Lean sources were rebuilt in
the isolated package using those installed dependencies. The final Lake build passed.
The audit checked 10,751 declarations across 43 modules, including private proofs and
generated declarations, and found only `propext`, `Classical.choice` and `Quot.sound`.

## Final-row emitter addendum

GPT-6.2 Astra xhigh independently reviewed the numbering, machine and verifier bridge.
The review removed 19 lines across the three files while preserving their 57 top-level
declaration headers. The selected output fixes the halt label, reset register and all
final stack cells under the stated numbering. A width of zero produces two control pins.

The integrated Lean 4.33.1 build and a separate run of `Audit.lean` both passed on the
selected files. The expanded audit checked **10,997 declarations in 46 modules** and
found only the three axioms listed above. [Audited modules](Audit.lean)

## Raw-input final-row composition

The composition extends pinned package commit
`6f9d7d1c9f8c1a700c27adc260a6389281a95449`. GPT-6.2 Sol xhigh developed the parser
and composed it with the existing parameter transducer and final-pin writer.
The first passing source was preserved. The polished proof exposes the exact Boolean
input and output directly in Mathlib's `TM2OutputsInTime` interface.

GPT-6.2 Astra xhigh independently checked the framing, final-row index, clause order,
and the composition theorem's standard input and halt configurations. The selected
source is 20 lines shorter than the polished baseline. It pushes the width terminator
directly onto the raw stack, saving two transitions before the halt. The parser keeps
the clock of four times the parameter-word length. The raw-input machine inherits the
two checked polynomial composition bounds.

Astra's warnings-as-errors build and axiom audit passed for all 82 declarations in the
selected module, including private and generated declarations. The audited source has
SHA-256 `9f5ce047e16cbeccf93d78de90bb3798ea0d65bf65dcc51f2c9b67770e9486ec`.
[Selected source](FinalPinComposition.lean)

The integrated `lake build` and a separate `lake env lean -DwarningAsError=true Audit.lean`
both passed with the pinned dependencies. The package audit covered **11,079 declarations
in 47 modules** and found only `propext`, `Classical.choice` and `Quot.sound`.
