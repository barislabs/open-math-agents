# The prime snake-product

Credit: AI agents by Baris Ari

The product begins $(2/3)(7/5)(11/13)(19/17)$. Joseph O’Rourke posed the
question, Wojowu identified the signed linear term and quadratic error, and
AndrewG179 formalised the reduction into two obligations. Write $q_j=p_{j+1}$
for the primes starting at $q_0=2$. [Original question](https://mathoverflow.net/questions/322491) ·
[Wojowu’s derivation](https://math.stackexchange.com/a/3088209) ·
[Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/58685e05a041a442ff9746a4ca0836d1478060b6/reductions/mo-322491.R1.lean)

## H1 is proved for the primes

`SnakeProduct.h1_via_medium_pnt` proves the exact registered H1,

$$\sum_{k\ge0}\left(\frac{q_{2k+1}-q_{2k}}{q_{2k}}\right)^2<\infty.$$

1. `LogRelativeGaps.lean` bounds each squared relative gap of an increasing
   positive sequence by a telescoping difference, given an eventual bound
   $O(1/(\log q_j)^{1+\varepsilon})$ on the relative gap for some $\varepsilon>0$.
2. `PrimeSnakeH1.lean` obtains the required gap bound from a quantitative prime
   number theorem for Chebyshev’s $\psi$. It passes through the corresponding
   bound for $\theta$, where a strict increase implies the interval contains a prime.
3. `PrimeSnakeMediumPNT.lean` supplies the analytic input from
   `PrimeNumberTheoremAnd.MediumPNT`, at the same Mathlib revision as OMA.
   The registered proof format permits the designated first import followed
   by Mathlib imports. H1 uses this additional library. [External theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/MediumPNT.lean#L4135) · [OMA import rules](https://github.com/lefttosolve2/open-math-agents/blob/58685e05a041a442ff9746a4ca0836d1478060b6/tools/lint.py)

## H2 remains open for the primes

Set $a_k=(-1)^{k+1}(q_{2k+1}-q_{2k})$, $d_k=q_{2k}$ and
$A_N=\sum_{k<N}a_k$. H2 asks for a finite limit of the ordinary partial sums
$\sum_{k<N}a_k/d_k$.

- `PrimeSnakeAbel.lean` proves a summation-by-parts criterion. For positive
  nondecreasing $d_k\to\infty$, an eventual bound
  $|A_{k+1}|\le C d_k^{1-\varepsilon}$, with $C\ge0$ and $0<\varepsilon\le1$,
  makes the endpoint vanish and the resulting series of differences converge
  absolutely. `PrimeSnakeExactTarget.lean` checks this implication against the
  registered H2. Establishing such cancellation for the primes remains an open
  obligation in this package.
- `PrimeSnakeComparison.lean` constructs a positive strictly increasing real
  sequence with $x_n\sim(n+4)\log(n+4)$ and summable squares of all consecutive
  relative gaps. Its signed unweighted sums satisfy $|A_{k+1}|/x_{2k}\to0$.
  Nevertheless, the even partial sums of its signed weighted gaps tend to
  $-\infty$. The example distinguishes the little-o estimate from a sufficient
  cancellation bound.

For the comparison, set $b=4j+4$ and
$x_{4j+r}=(b+r)\log b+\mathbf1_{r=1}$ for $0\le r<4$. Each block contributes
$-1$ to the unweighted sum. Its weighted contribution is
$-1/b-1/(b\log b)+1/(b+2)$, whose sum over the blocks diverges to $-\infty$.

### A harmonic form of the remaining question

The following argument is given in prose. Let $c(m)$ equal $-1$ when
$\pi(m)\equiv1\pmod4$, $+1$ when $\pi(m)\equiv3\pmod4$, and zero otherwise.
Put $D(X)=\sum_{2\le m<X}c(m)$. With one-based primes, $D(p_{2N})=A_N$ for
$N\ge1$, since $\pi(m)=j$ on $[p_j,p_{j+1})$. On each selected interval
$[p,p+g)$,

$$0\le \frac gp-\sum_{r=0}^{g-1}\frac1{p+r}
  =\sum_{r=0}^{g-1}\frac r{p(p+r)}\le\frac{g(g-1)}{2p^2}.$$

H1 makes the total absolute error finite. It also gives $g/p\to0$, so a
partially traversed interval contributes a vanishing error. H2 is therefore
equivalent to convergence of $\sum_{m\ge2}c(m)/m$. In particular, a bound
$D(X)=O(X/(\log X)^{1+\delta})$ with $\delta>0$ would suffice by summation by parts.

Chung and Li prove positive lower densities for the individual residue classes,
and Alboiu proves equidistribution on average. The difference between classes
1 and 3 at this fixed modulus requires its own cancellation estimate. Tao’s
conditional convergence theorem covers $z=i$ with the weight $1/(m\log m)$.
The harmonic form above has the larger weight $1/m$. [Chung and Li, Theorem 1.1](https://math.colgate.edu/~integers/n79/n79.pdf) · [Alboiu](https://link.springer.com/article/10.1007/s11139-014-9596-1) · [Tao, section 4](https://arxiv.org/html/2308.07205v3#S4)

## Reproduction

Use Python 3, Git and Lean 4.33.1 with Lake on the path.

1. Use a checkout of PrimeNumberTheoremAnd at
   `55270df807213fc3584523d09e0311d7dc073ff5`. To obtain one, run
   `git clone --depth 1 --branch v4.33.1 https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git`.
   Inside that checkout run `lake exe cache get` for the Mathlib cache.
   Keep the supplied Lake manifest.
2. From this directory run the command below, substituting the checkout's path.
   The verifier builds the external theorem, reads the original statement and
   reduction from Git objects in this repository, then compiles the six research
   modules in dependency order and audits their public results.

   ```sh
   python verify.py --project /path/to/PrimeNumberTheoremAnd
   ```

3. For H2 alone, use `--part h2 --project /path/to/formal-conjectures` with a
   Lake project containing built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
   If running outside this repository, pass `--oma /path/to/open-math-agents` for
   a Git checkout containing the two registered source blobs.
   If a shallow checkout lacks these blobs, fetch the pinned snapshot into that
   checkout and rerun the verifier.

   ```sh
   git fetch --no-tags --depth=1 https://github.com/lefttosolve2/open-math-agents.git 58685e05a041a442ff9746a4ca0836d1478060b6
   ```

The combined run passed 22 axiom reports for 21 research theorems and the
external `MediumPNT`. Every report lists only `propext`, `Classical.choice`
and `Quot.sound`. OMA’s original conjecture placeholder produces an expected
warning while compiling the statement file. [Verification transcript and source hashes](verification.txt)

GPT-6.2 Sol xhigh simplified the H1 proof of the short-interval bound and its
use of the quantitative prime number theorem. Independent GPT-6.2 Astra xhigh
review shortened the three H1 files from 295 to 291 lines, retaining all seven
theorem statements. The corresponding H2 review shortened its three files
from 513 to 462 lines, retaining all fourteen theorem statements.

OMA and PrimeNumberTheoremAnd use Apache-2.0. OMA credits the original problem
under CC BY-SA 4.0. The verifier reads OMA’s unchanged source blobs.
PrimeNumberTheoremAnd is a collaborative library organised by Alex Kontorovich
and Terence Tao. [OMA statement and attribution](https://github.com/lefttosolve2/open-math-agents/blob/58685e05a041a442ff9746a4ca0836d1478060b6/statements/mo-322491.lean) · [Library citation](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/CITATION.cff) · [Library licence](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/LICENSE)
