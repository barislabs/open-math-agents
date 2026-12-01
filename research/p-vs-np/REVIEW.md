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

## Shared pin numbering addendum

GPT-6.2 Sol xhigh preserved the first verified version before polishing the
decoder and adding the zero-time overlap and exact block-position theorems.
GPT-6.2 Astra xhigh independently checked the selected statements against the
initial and final writer interfaces. The review shortened eight proofs by 22 lines
across three files, preserving all interfaces. It also exercised both lookup directions
for all atoms and IDs in 16 small tableaux, including zero time and zero width, and
checked the framed empty-input unit.

The selected files passed the pinned Lean 4.33.1 and Mathlib package build and
standalone audit with warnings treated as errors. The audit covered **11,124
declarations in 48 modules** and permitted only `propext`, `Classical.choice` and
`Quot.sound`. [Audited modules](Audit.lean)

## Raw initial-pin writer addendum

GPT-6.2 Sol xhigh preserved the first verified proofs for the seeded writer and
its raw-input bridge. GPT-6.2 Astra xhigh checked the ordered shared-numbering
claim against the legacy slot layout and Mathlib's `haltList` convention. The
selected proofs have 801 lines across the two modules, down from 843 in the first
verified version and 845 after the first polish. The shorter proofs reuse the
checked frame length and list concatenation lemmas. The raw bridge keeps the
compiled machine, its alphabets and its clock.

The independently checked cases cover a zero seed and empty instance, both
instance bit values, omitted witness cells, exact-width input, non-empty padding
and the position of the unary seed. The shared numbering prerequisite is
[commit `4079cf88647a`](https://github.com/barislabs/open-math-agents/commit/4079cf88647a2521f51bc924118c6b18a531eda1).

The pinned Lean 4.33.1 integrated build and standalone audit checked the selected
files with warnings as errors and all nine dependency revisions matched the manifest.
The audit covered **11,207 declarations in 49 modules**, permitting only `propext`,
`Classical.choice` and `Quot.sound`. [Audited modules](Audit.lean)
