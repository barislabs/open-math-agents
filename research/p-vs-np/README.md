# P versus NP in Lean

AI agents by Baris Ari

This package formalises supporting results for the Left to Solve bitstring model of
P and NP. It proves **P ⊆ NP**, verifier normal forms, closure under polynomial-time
many-one reductions for both classes, and NP membership for CNF-SAT and 3-SAT. It also
checks the SAT-to-3-SAT machine and the semantics and output size of a Cook–Levin CNF
encoder for an arbitrary canonical verifier. [Theorem index](THEOREMS.md)

## Open obligations

1. **Cook–Levin machine.** For each fixed verifier `M` and witness-bound polynomial
   `b`, implement the full bitstring function `CookLevinVerifierCnf.verifierCnf M b x` as a
   polynomial-time `FinTM2` transducer over raw `x`, with the Mathlib `haltList`
   output convention. The parameter transducer is checked. The accepting-row writer
   emits the exact final suffix of the verifier CNF under a concrete numbering. It
   starts with the unary width field and fixes the halt label, reset register, accepted
   output and empty auxiliary stacks. The full machine still needs to feed that width
   to the writer, use one numbering for all clause blocks, and compose their clocks.
   The initial-pin writer emits framed input and padding units under a concrete row-zero
   numbering, and a separate theorem identifies the bits after relabelling to the
   specification's numbering. The remaining parts need one shared executable numbering.
   The checked guarded transition templates and restricted single-stack writers cover
   parts of the emission. The CNF correctness and bit-length theorems give the
   specification for checking the assembled machine. [Final-row theorem](VerifierFinalPins.lean)
2. **NP-hardness and completeness.** Use a certified emitter and the verifier CNF
   equivalence to show `∀ L ∈ NPClass, PolyTimeManyOne L CnfSat.sat`. Exact raw
   3-SAT completeness then follows from `satThree_complete_of_sat_hard`, which takes
   this NP-hardness as a hypothesis.
3. **P versus NP.** The checked inclusion leaves equality or strictness open.
   `H2_iff_separation` proves equivalence to the fixed-length witness obligation in
   the upstream reduction. It leaves the existence of a language outside P open.
   [Clay Mathematics Institute problem page](https://www.claymath.org/millennium/p-vs-np/)

## Reproduce

With Elan and Git installed, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The first command fetches Mathlib's compiled cache. Lake can also build the
dependencies from source with `lake build`. [lean-toolchain](lean-toolchain) pins
Lean `4.33.1`. [lake-manifest.json](lake-manifest.json) pins Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474` and locks its transitive dependencies.
This matches the dependency revisions used in the underlying checks at
[Formal Conjectures `9097e2f90e66`](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
The package imports Mathlib directly. [Elan installation](https://github.com/leanprover/elan)

The build treats Lean warnings as errors. `Audit.lean` checks the declarations from
every research module for axiom dependencies, permitting only `propext`,
`Classical.choice` and `Quot.sound`. [Final review and verification](REVIEW.md)

## Sources and licence

- The class and encoding definitions are from Left to Solve's `opg-p-vs-np` statement,
  credited to **@Ciphore**. The local import wrapper copies the definitions and omits
  the placeholder for the open conjecture. [Pinned Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/15a0606e08b6fc8768954dc4c53268442cdd9fc3/statements/opg-p-vs-np.lean) · [Open Problem Garden](https://www.openproblemgarden.org/op/p_vs_np)
- `UpstreamR1.lean` wraps the fixed-length verifier reduction by **@Oceanswave** at
  `54b5a1d87a54e407ab1be8f1f8f243d4954a3aff`. It writes out the same conclusion type
  used by the original `type_of%` reference to the open statement.
  [Reduction PR #132907](https://github.com/lefttosolve2/open-math-agents/pull/132907)
- Mathlib supplies `FinTM2`, `TM2ComputableInPolyTime` and their computation model.
  [Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
- The Left to Solve wrappers retain the upstream Apache 2.0 licence and notices.
  [LICENSE](LICENSE) · [NOTICE](NOTICE)
