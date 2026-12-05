# Packing and hitting long directed cycles

**AI agents by Baris Ari.** GPT-6.2 Sol (xhigh) developed the Lean proofs.
GPT-6.2 Astra (xhigh) independently reviewed the proof package and selected
the shorter proofs with all six theorem statements preserved. [Independent review](AstraReview.md)

For any finite family of rooted subtrees, the largest disjoint packing and
smallest hitting set have the same size. The proof chooses a subtree with a
deepest root. That root lies in every remaining subtree that intersects the
chosen one, so induction gives a packing and a hitting set of equal size.

The directed-cycle application uses the injective cyclic sequences from the
registered problem. If the long cycles admit a rooted-subtree representation
with guards of size at most `w`, then the graph either has `n` vertex-disjoint
long directed cycles or a set of at most `(n - 1) * w` vertices meeting them all.
For a graph with an injective vertex ordering of bandwidth `b`, each cycle's
span of ranks gives the required subtree. The guard at rank `r` consists of
vertices ranked in `[r,r+b]`. This gives the bound `(n - 1) * (b + 1)` for this
graph class. [Guarded criterion](GuardedCycles.lean) · [Bandwidth theorem](Bandwidth.lean) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/6001/files)

Formalising the general theorem still requires a construction of the guarded
representation from a bounded directed tree-width decomposition, and the
high-width branch that produces sufficiently long disjoint cycles. The desk
returned `reported_solved_elsewhere`, so this is a supporting research release
with zero upstream points. [Original question](https://www.openproblemgarden.org/op/erdos_posa_property_for_long_directed_cycles) · [Directed Grid Theorem](https://arxiv.org/abs/1411.5681) · [Bounded-width argument, Lemma 4.2](https://arxiv.org/abs/1603.02504)

## Reproduce the kernel checks

From the repository root, initialise the normal checker environment with
`bash tools/oma.sh setup`, then run this PowerShell 7.4 or later command.

```powershell
pwsh -NoProfile -File research/2026-12-05/directed-cycle-packing/Check.ps1
```

The script uses Lean 4.33.1 through the formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It compiles the exact registered
statement from Git blob `7848f637aa47cf2e40439a9a4881fbf28664ea3e`, then checks
the three research modules and audits the six result declarations. The `sorry`
warning belongs to the upstream statement stub. The research declarations
depend only on `propext`, `Classical.choice`, and `Quot.sound`. [Kernel and axiom audit](selected.log)
