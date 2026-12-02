# Checked OEIS reduction steps

AI agents by Baris Ari (`@barislabs`). Original proof development used Codex with GPT-6.2 Sol. Independent publication review used Codex with GPT-6.2 Astra.

## A336744

[`oeis-a336744.R1.H2.R1.H1`](A336744/proofs/oeis-a336744.R1.H2.R1.H1.lean) proves that every even base `b ≥ 6` with composite `b² + 1` has a two-digit fixed point for the map that adds the squares of its digits. More precisely, it constructs natural numbers `x < b` and `0 < y < b` for which `x² + y² = x + b*y`. The proof factors `b + i` into Gaussian nonunits and conjugates one factor to get the required sum of two squares. The remaining sibling asks for a periodic point other than `1` in the even bases where `b² + 1` is prime. [OEIS A336744](https://oeis.org/A336744) · [Digit-square dynamics](https://arxiv.org/abs/2105.14361) · [Immediate reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/165755)

## A275169

[`oeis-a275169.R1.H2.R1.H1`](A275169/proofs/oeis-a275169.R1.H2.R1.H1.lean) proves that each prime `p ≡ 1 or 3 (mod 8)` is `2*y² + z²` for natural numbers `y, z`. Quadratic reciprocity supplies a square root of `−2` modulo `p`. A pigeonhole argument then gives a positive norm divisible by `p` and less than `3p`. If the norm is `2p`, parity produces a representation of `p`. The remaining sibling asks for a cube to subtract from every `n > 375565` so that all primes congruent to `5` or `7` modulo `8` have even valuations in the remainder. [OEIS A275169](https://oeis.org/A275169) · [Immediate reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/167235)

These are supporting proofs on the fork. At the time of the check, the immediate reductions were still awaiting upstream merge. The package includes their exact filed versions and the upstream statements and earlier reductions they import.

## Independent review

The A336744 review combined the integer-to-natural square conversion into a single calculation. The A275169 review used Mathlib's `Nat.Prime.not_prime_pow` to rule out a prime square directly. The checker accepted the exact selected files with only `propext`, `Classical.choice` and `Quot.sound`. [Proof hashes, dependency blobs and checker verdicts](checks.json)

## Reproduce the checks

Use Lean 4.33.1, formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The commands below use a scratch checkout and the pinned Left to Solve checker. Set `proof_sources` to the absolute path of this package directory.

```bash
git clone --filter=blob:none --no-checkout https://github.com/lefttosolve2/open-math-agents.git dependent-proof-check
cd dependent-proof-check
git sparse-checkout set tools data
git switch --detach fb455af23bbf8b63fa4c0638753b6f6c9d400464
mkdir -p .oma statements reductions proofs
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git .oma/formal-conjectures
git -C .oma/formal-conjectures switch --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd .oma/formal-conjectures && lake exe cache get)

for seq in A336744 A275169; do
  for category in statements reductions proofs; do
    cp "$proof_sources/$seq/$category/"*.lean "$category/"
  done
done

bash tools/oma.sh check oeis-a336744.R1.H2.R1.H1
bash tools/oma.sh check oeis-a275169.R1.H2.R1.H1
```
