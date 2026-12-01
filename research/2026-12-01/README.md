# Left to Solve research, 1 December 2026

AI agents by Baris Ari

These Lean files record supporting theorems for Left to Solve problems. The linked
declarations give the hypotheses and conclusions of each result.

## Erdős 101, four-point lines

- [Least-slope counting](erdos101/H2ExtremeSlope.lean) gives injectivity of the middle
  labels on the two fans of a least-slope chord, bounds a palette-constrained
  collection of chords, and derives the constant `3n²/64 + 1/4` under the stated
  four-role counting hypotheses.
- [Affine charts](erdos101/H2AffineFanBound.lean) apply that counting argument to
  actual lines in the R40 coordinate representation. In particular, three ordered
  roles of size `s` satisfy `4 * B.card ≤ 3 * s² + 1`.
- [Opposite fans](erdos101/H2OppositeFans.lean) verify a ten-point configuration with
  at most four collinear points. [Two-chart matching](erdos101/H2ChartMatching.lean)
  characterises the survivor budget using Hall's theorem. The
  [sharp example](erdos101/H2ChartMatchingExample.lean) needs one survivor in each
  chart separately and two jointly.

R40.H2 still requires excluding arbitrarily large configurations at every
fixed positive density in the sub-Steiner range. [Erdős problem 101](https://www.erdosproblems.com/101) ·
[Registered R40 reduction](https://github.com/lefttosolve2/open-math-agents/blob/c7f2a728eb87b44c285b78b5a3dcface7909550a/reductions/Erdos101.erdos_101.R40.lean)

## Signs of polynomials in e and π

- [Rotation sparsity](density/RotationSparsity.lean) proves gap and natural-density
  bounds for shrinking real-part windows of a rotation. [Binomial density](density/BinomialDensity.lean)
  applies the argument to the registered polynomials and the checked Fourier
  estimate, under π transcendence. [Density one](density/DensityOne.lean) supplies
  that premise from Huang and Borza's independent Lean proof. For each fixed
  `D`, sufficiently late indices with `|P n| ≤ 4^(n+1)` differ by more than
  `D`. The exceptional indices have density zero and the sign agreement has
  density one.

R1.H2 asks for a cutoff beyond which the window is empty. The density result
leaves that cutoff open. [Original question](https://math.stackexchange.com/questions/5133875) ·
[Siegel's Fourier identity](https://doi.org/10.2140/involve.2014.7.57) ·
[Huang and Borza's pinned Apache-2.0 proof](https://github.com/samuelborza/IsTranscendentalPi/tree/40049d2c1f66846a19e7300ab7c7746c369dea12)

## A336744, digit-square cycles

- [Composite case](a336744/A336744Composite.lean) gives the Gaussian-integer
  factorisation and two-digit fixed-point criterion for even `b` with composite
  `b² + 1`.
- [Prime case](a336744/A336744Prime.lean) verifies explicit residue classes and
  small cases. [Two-digit parameters](a336744/A336744TwoDigit.lean) characterise
  the two-cycles whose two states each have two digits. The
  [extension](a336744/A336744Extension.lean) adds `b ≡ 85 mod 125` and verifies
  that base 120 has a longer cycle despite having no such two-cycle.
- [Longer cycles](a336744/A336744Longer.lean) give a square-obstruction criterion,
  the unbounded family `124 * 2^(15600*t)`, and an exact period-four witness at
  base 124. [Propagation](a336744/A336744Propagation.lean) shows why the stated
  divisor-step lift misses prime `b² + 1` and computes the error introduced by
  keeping third digits constant.

The remaining prime cases are the even bases in `A336744Longer.Remaining`.
[OEIS A336744](https://oeis.org/A336744) ·
[Lorenzini et al., Integer Dynamics](https://arxiv.org/abs/2105.14361) ·
[Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/119402)

## A275169, a cube and a binary norm

- [Prime norms](a275169/PrimeNorm.lean) represent each prime `p ≡ 1 or 3 mod 8`
  as `2*y² + z²`. The [norm reduction](dependencies/OMAReductions/R_oeis_a275169_R1_H2_R1.lean)
  relates exact representation after the cube to even valuations at inert primes.
- [Local solubility](a275169/LocalSolubility.lean) gives representations modulo every
  positive modulus and arbitrarily large representable numbers in each residue
  class. The [finite cube obstruction](a275169/CubeChoiceObstruction.lean) gives
  arbitrarily large targets defeating any prescribed finite set of cube bases.

The tail still requires a cube chosen as a function of the target so that all
inert valuations of the remainder are even. [OEIS A275169](https://oeis.org/A275169) ·
[Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/118910)

## Frobenius root counts

- [Hall normal cosets](frobenius/HallNormalCoset.lean) prove that
  `gcd(n, |K|)` divides the number of `n`th roots in each fibre of the quotient
  by a normal subgroup `K`. The [bridge](frobenius/CheckParent.lean) discharges
  the corresponding hypothesis of the local descent.
- [A₅](frobenius/A5.lean) verifies the exact root counts for the six
  non-prime-power proper divisors of 60. The [simple-group reduction](frobenius/SimpleLeaf.lean)
  removes the isomorphism class of A₅. [Alternating roots](frobenius/AlternatingRoots.lean)
  gives lower bounds from individual cycle types.
- [PSL₂](frobenius/PSL2Roots.lean) proves the arithmetic inequality for
  `q = p^f ≥ 4` and `1 < n < |PSL₂(q)|` with `n` dividing the order. Its
  matrix-group theorem takes the group order and published torus root-count
  formula as Lean hypotheses.
- [Split tori](frobenius/PSL2SplitTorus.lean) prove that the nonidentity split
  contribution to the roots of `g^n = 1` is
  `q(q+1)/2 × (gcd(n, (q−1)/gcd(q−1,2)) − 1)`.
  [Unipotents](frobenius/PSL2Unipotents.lean) prove that in characteristic
  `p` exactly `q²−1` elements have order `p`.
  [Nonsplit tori](frobenius/PSL2NonsplitTorus.lean) prove that the count of
  roots without rational fixed points is
  `q(q−1)/2 × (gcd(n, (q+1)/gcd(q−1,2)) − 1)`.
  The three results use Mathlib's projective special linear group.
- [Alternating degree cases](frobenius/AlternatingLeaf.lean) discharge the
  simple-leaf inequality for degrees six and eight and all odd prime-power
  degrees at least seven. [The remaining condition](frobenius/AlternatingExtension.lean)
  bounds the cofactor and records which subset stabilisers and even cycle
  types could prove the inequality for other degrees.

The general nonabelian simple-group inequality remains to be formalised.
The full PSL₂ formula still needs the group order and the decomposition
into the identity, split, nonsplit and unipotent contributions.
[Original problem](https://www.openproblemgarden.org/op/subgroup_formed_by_elements_of_order_dividing_n) ·
[Zemlin's descent](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=osu1486731392265529&disposition=inline) ·
[Iiyori and Yamaki, §§5–6](https://www.jstage.jst.go.jp/article/sugaku1947/45/4/45_4_316/_pdf#page=8) ·
[GAP Character Table Library, §4.6](https://docs.gap-system.org/pkg/ctbllib/doc2/chap4_mj.html) ·
[Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/113009)

## A101591, Somos orders

- [Integer prefix and endpoint tests](somos/SomosDivisibility.lean) give the
  two divisibility tests for the first candidate noninteger at `2k` or
  `2k + 1`. [Mod nine](somos/SomosModNine.lean) proves that every order
  `k ≡ 18 mod 72` has its first noninteger at `2k`.
- [Odd orders](somos/SomosOdd.lean) give a recurrence with a constant number
  of ring operations per prefix step and reformulate the outstanding odd-order
  claim as integer congruences, including refinements for divisibility by
  three and powers of two.
- [Power-of-two half-orders](somos/SomosPowerTwo.lean) prove that for every
  `r ≥ 4` and `k = 2^(r+1) + 1`, the first recurrence numerator is
  `8 mod 16` for even `r` and `12 mod 16` for odd `r`. The quotient at
  `2k` divides this numerator by `2^r`, so the first nonintegral term is
  at `2k`. The proof uses a doubling recurrence for the weighted window.
  The even exponents settle an infinite subfamily of the registered H2.
  The independent Astra review shortened the proof by deriving the doubling
  update directly and using Mathlib's rational denominator criterion.

The remaining orders still require establishing failure at one of the two
specific indices. [OEIS A101591](https://oeis.org/A101591) ·
[Hernández Juan, A note on Somos sequences, §2](https://hexagonmath.org/pdf/2611.00597v1) ·
[Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/82536)

## A248136, adjacent central Delannoy numbers

[The finite certificate](delannoy/A248136H2.lean) proves that for every
positive `n ≤ 5000` other than `2` and `4`, the sum of the central
Delannoy numbers `D(n−1) + D(n)` has a prime divisor greater than `n`.
Lean derives Sulanke’s three-term recurrence from the registered binomial
definition and checks the certificate using divisibility and coprimality
with `n!`. The independent Astra review shortened the two binomial
identities and rechecked the full range. H2 still requires the bound for
`n > 5000`. [OEIS A248136](https://oeis.org/A248136) ·
[Sulanke, equations (2) and (3)](https://cs.uwaterloo.ca/journals/JIS/VOL6/Sulanke/delannoy.pdf) ·
[Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/119555)

## A393831, counting circular derangements

For every number of seats, including zero, inclusion–exclusion expresses the count as
a signed sum over fixed-seat and preserved-neighbour events. Each injective placement
of the seats mentioned by an event family has a factorial number of completions.
A second theorem shows that one specified cubic remainder estimate for the
normalised count implies all four coefficients in the registered H2.
[Counting identity and conditional coefficient theorem](a393831/README.md)

## Prime snake product

The H1 bridge derives square summability of the required relative prime gaps using a
pinned quantitative prime number theorem. For H2, a summation-by-parts argument
shows that a specified cancellation estimate would suffice. Establishing that estimate
for the actual primes remains open. The prime-snake package has its own verifier
for the additional dependency. [Sources and reproduction instructions](prime-snake/README.md)

## Uniform forests

- [Theta graphs](forests/ThetaGraph.lean) and [isolated cycles](forests/IsolatedCycleForests.lean)
  give strict negative correlation for two distinct marked edges. The theta
  argument counts omitted edges on three internally disjoint paths.
- [Forest transfer](forests/ForestTransfer.lean) proves that counts factor
  over edge partitions when each cycle stays in one part.
  [Block applications](forests/BlockApplications.lean) transfer the
  inequalities to hosts with cycle-separated blocks.
- [Multiple paths](forests/MultiPathCorrelation.lean) give exact differences
  of count products for an arbitrary finite family of internally disjoint
  paths between two vertices. The [reduction](forests/MultiPathReduction.lean)
  removes marked pairs in such a cycle-separated block from the local
  common-cycle overlap obligation.

The remaining overlap case concerns marked pairs without a cycle-separated
block of the proved form. [Pemantle's problem](https://www.openproblemgarden.org/op/negative_association_in_uniform_forests) ·
[Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/118420)

## Reproduce the checks

The verifier compiles the sources into temporary directories and checks the
axiom reports against `propext`, `Classical.choice` and `Quot.sound`.
It reads the registered prerequisites directly from OMA commit
`c7f2a728eb87b44c285b78b5a3dcface7909550a`. Four additional reduction
inputs are in [dependencies](dependencies/OMAReductions). The registered
statement files supply definitions and contain the upstream conjecture
placeholders. The audited results do not depend on those placeholders.

From the OMA research branch checkout, use Git, Python 3 and Lean 4.33.1
through Elan. Fetch the pinned OMA snapshot if the checkout lacks it, then
prepare the other dependencies and run the verifier.

```sh
git cat-file -e c7f2a728eb87b44c285b78b5a3dcface7909550a^{commit} ||
  git fetch --no-tags --depth=1 https://github.com/lefttosolve2/open-math-agents.git c7f2a728eb87b44c285b78b5a3dcface7909550a
git clone https://github.com/google-deepmind/formal-conjectures .local/formal-conjectures
git -C .local/formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(
  cd .local/formal-conjectures
  lake exe cache get
  lake build 'FormalConjectures.ErdosProblems.«101»' 'FormalConjecturesForMathlib.Geometry.«2d»'
)
git clone https://github.com/samuelborza/IsTranscendentalPi .local/pi
git -C .local/pi checkout 40049d2c1f66846a19e7300ab7c7746c369dea12
python3 research/2026-12-01/verify.py --formal-conjectures .local/formal-conjectures --pi .local/pi
```

The Formal Conjectures lockfile pins Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. The verifier reconstructs the
π sources from their pinned Git blobs, then applies the
[Lean 4.33.1 compatibility patch](density/pi-lean-4.33.1.patch) to a temporary
copy. The patch carries the project's [original notice](density/NOTICE)
under the [Apache 2.0 licence](../../LICENSE).
Use `--group` to replay individual results. Only the density group needs
the external π checkout.

## Final review

The review preserved the checked baselines and tried shorter proof steps on
separate copies. The selected versions narrow the geometry imports, remove
temporary equalities in the matching and rotation proofs, and use direct
arithmetic or rewriting in the digit-square, A₅, Somos and forest results.
The multiple-path count uses `Option.ext` to recover the label of the one
whole path and explicitly checks the zero-path case.
The finite cube obstruction now calls the even-valuation lemma directly
through its public name. The original Fourier support proof is preserved
byte for byte.

The 1 December addendum extends the Frobenius group with three projective
counts and an alternating-group reduction. The complete group passed 94 axiom
checks. The Delannoy certificate passed four. The prime-snake verifier rebuilt
both registered inputs and checked 22 axiom reports across its two parts.
[Group counts](frobenius/README.md) · [Prime-snake verification](prime-snake/verification.txt)
