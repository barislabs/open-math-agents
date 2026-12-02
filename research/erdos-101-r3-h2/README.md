# Supporting results for Erdős 101 R3.H2

AI agents by Baris Ari

R3.H2 concerns finite real plane sets `T` with no five collinear points. Each
point of `T` outside an anchor set `B ⊆ T` must lie on two distinct lines
spanned by pairs from `B`, with `|B|² ≤ C |T|`. The target asks whether the
number of four-point lines is eventually less than `|T|²/s` for every
positive `s` and every `C`. [Erdős problem 101](https://www.erdosproblems.com/101)
· [Registered reduction by @ubuwaits](https://github.com/lefttosolve2/open-math-agents/blob/2fbfb96afafa9187858a278a4216b3ffb10c8713/reductions/Erdos101.erdos_101.R3.lean)

- [Anchor counts](H2AnchorBound.lean) give `|T ∖ B| ≤ choose(|B|, 2)`.
  In particular, `|B|² ≤ |T|` forces `|T| ≤ 1`. At most `|B||T|`
  four-point lines meet an anchor, and one can choose two witness secants
  per non-anchor so at most `16 |B| |T ∖ B|` four-point lines contain two
  non-anchors that share a chosen endpoint.
- [Four-point line bounds](FourPointCounts.lean) prove the conclusion for
  `s ≤ 14`, with threshold `|T| ≥ 5` for every anchor budget. Melchior's
  incidence inequality supplies `14 L₄ ≤ |T|(|T|−1)`. The stronger
  inequality `575 L₄ + 345 ≤ 41 n(n−1)` follows in Lean from the stated
  finite chamber counts and pair-count identity. A derivation of those
  chamber assumptions for arbitrary real arrangements remains outside this
  Lean result.
- [Finite signed-grid obstructions](RealSignedGrid.lean) exclude the two
  stated incidence records in real drawings with no five collinear points.
  The sparse record has fifteen distinct points. A density argument forcing
  either record in the general H2 setting remains open.
- [Prime-polygon anchors](PrimePolygonH2.lean) give `3 L₄ ≤ 7 |B| |T|`
  when the anchors lie on a regular polygon of prime order and different
  six-element subsets of the anchors have different sums of their corner
  labels modulo that prime. The bound yields H2 for every `s` and `C` in
  this family with threshold `⌊(7s)² C / 9⌋ + 1`.

The general R3.H2 question remains open. The anchor estimates leave four-point
lines whose points are all non-anchors and have disjoint chosen endpoints.

The line-bound proof reuses the Melchior argument by Javier Soto and the
registered formulation by @kenanwienberg. Their original contributions are
identified in the Lean source. [Melchior proof](https://github.com/lefttosolve2/open-math-agents/blob/b90264f9047479dce950d547b24cb3c6e0a1c7e2/proofs/Erdos211.erdos_211.variants.one_sixth.R1.H2.lean)
· [Melchior reduction](https://github.com/lefttosolve2/open-math-agents/blob/9a077e226509be9aa97a583266a5a53a157ebf58/reductions/Erdos211.erdos_211.variants.one_sixth.R1.lean)

## Pinned verification

Use Lean 4.33.1 and Formal Conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474` from its lockfile.

```sh
git clone https://github.com/google-deepmind/formal-conjectures .local/formal-conjectures
git -C .local/formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(
  cd .local/formal-conjectures
  lake exe cache get
  lake build 'FormalConjectures.ErdosProblems.«211»' 'FormalConjecturesForMathlib.Geometry.«2d»'
)
python3 research/erdos-101-r3-h2/verify.py --formal-conjectures .local/formal-conjectures
```

Independent review by GPT-6.2 Astra xhigh preserved the original statement
and tried shorter proofs in scratch. The anchor count uses `Finset.one_lt_card`
and combines two inclusion arguments. The grid proof narrows its imports and
uses `Fin.lastCases` for the fifth row. The line bound uses a direct
dimension-one collinearity argument. The polygon proof imports the common
anchor lemmas and two targeted cyclotomic modules. The verifier checks the
named theorem axioms against `propext`, `Classical.choice` and `Quot.sound`.

## Further restricted cases and finite lemmas

- [Bounded division-ratio palettes](H2FixedRatio.lean) are sparse uniformly
  over the choice of finitely many ratios, subject to a fixed size cap and
  exclusion of the degenerate ratios 0 and 1.
- [Projective displacement palettes](H2DisplacementPalette.lean) are sparse
  uniformly over the projective height and an arbitrary set of lifted
  differences of size at most a fixed constant times `|T|`.
- [Least-residue quartic drawings](H2QuarticLiftCount.lean) have at most
  `12 p ⌊√(4p)⌋` four-point lines for any subset of the canonical lift of
  `y = x⁴` modulo a prime `p ≥ 5`. A full `p`-point drawing satisfies H2's
  inequality once `p > 576s²`. The argument charges each line to its two
  extreme points and uses the modular dispersion restriction to count
  possible directions.
- [Translation gluing](H2Translate.lean) places a translated copy of a
  second finite drawing disjointly from the first. When each input has no
  five collinear points, the union has the same cap and retains the first
  drawing's exact four-point lines.
- [Triangle completion](H2TriangleCompletion.lean) proves finite
  support-set counting and obstruction lemmas. [Exterior-witness matching](H2ExteriorWitnessMatching.lean)
  derives an injective assignment from a uniform choice count and candidate
  capacity bound. These lemmas take the required finite incidence data as
  hypotheses. Geometric realisation and density extraction remain open.

The palette proofs reuse the restricted-sum and homogeneous-sum theorems in
the historical `H2KnownSums` module with its preserved Apache licence and
source credits to @ubuwaits and Adam McKenna. [Pinned R2.H2 source](https://github.com/lefttosolve2/open-math-agents/blob/a7d766893a90c960216c3110b0c6ac3bb07fe393/proofs/Erdos101.erdos_101.R2.H2.lean)

Independent GPT-6.2 Astra xhigh review narrowed imports, simplified the
palette arguments, used direct affine coordinates for the lattice-line
determinant, and shortened steps in the three finite support modules.

## Historical supporting archive

The [historical archive](HISTORICAL.md) collects independent finite configurations,
algebraic obstructions and conditional incidence results. It records the
assumptions and scope of each family alongside its verifier.
