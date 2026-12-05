# Directed-cycle packing and hitting

Independent GPT-6.2 Astra review on 5 December 2026. The [clean build and axiom audit](selected.log) passed for all six public declarations. Each depends on exactly `propext`, `Classical.choice` and `Quot.sound`. The registered statement contains its upstream placeholder. None of the six results depends on that placeholder.

## Scope

The registered target asks for a bound depending only on the cycle length threshold ℓ and the packing size n, uniformly over finite digraphs. The registered cycle is an injective cyclic sequence whose consecutive vertices form arcs. Kawarabayashi and Kreutzer explicitly give the unrestricted conclusion in their introduction. [Registered source](https://www.openproblemgarden.org/op/erdos_posa_property_for_long_directed_cycles) · [The Directed Grid Theorem](https://arxiv.org/html/1411.5681)

The guarded criterion proves the registered packing and hitting alternatives with bound (n − 1)w for graphs supplied with a rooted-subtree representation and guards of size at most w. The bandwidth theorem constructs that representation for an injective vertex ordering of bandwidth at most b and gives the uniform bound (n − 1)(b + 1) on this class. Individual cyclic rotations may give distinct indices, but every packed pair has disjoint vertex ranges, so duplicate rotations cannot enter a positive-length packing together.

For unrestricted digraphs, a remaining obligation is to produce a sufficiently large packing or a useful representation with guard width bounded in terms of ℓ and n. The cited bounded directed-treewidth argument covers strongly connected minor models. This package establishes its own guarded-subtree criterion and supplies the bandwidth construction. [Amiri, Kawarabayashi, Kreutzer and Wollan, Lemma 4.2](https://arxiv.org/pdf/1603.02504#page=9)

## Selected sources

| File | Baseline lines | Selected lines | Baseline counted characters | Selected counted characters | Selected SHA-256 |
| --- | ---: | ---: | ---: | ---: | --- |
| [RootedPacking.lean](RootedPacking.lean) | 124 | 113 | 3,975 | 3,756 | `8b8e952993f6baad5e87b2561109f03f70656d2f30824d86f6b7a92228bc9e92` |
| [GuardedCycles.lean](GuardedCycles.lean) | 63 | 61 | 1,885 | 1,774 | `89e5973fc390a30876a731c05efb9784ebb17a62b2b747ccc943b37f9ff98623` |
| [Bandwidth.lean](Bandwidth.lean) | 90 | 77 | 2,673 | 2,378 | `9f8a91e7a2950219e64dadb19318e2606268319915d7da4a847b8c2101f669aa` |

The [audit module](Audit.lean) has SHA-256 `4c8a8fa5481c0d64b52faefd8b9e908e3204c5f73d347b03dc87e9515bb6fe7e`. All six public theorem signatures match the accepted baseline text exactly. Each proof module preserves the credit `AI agents by Baris Ari`.

The greedy proof uses Mathlib's comparison of finite-set cardinalities and its insertion theorem for pairwise-disjoint families. The cycle selector uses an embedding of the required finite index set directly into the packing. The bandwidth proof obtains cyclic invariance by iterating a rotation and simplifies its endpoint arithmetic.

The [reproducibility script](Check.ps1) built the upstream statement and all selected files in a fresh directory. Lean reported version 4.33.1 at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Formal Conjectures was at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The registered source used for the clean build hashed to Git blob `7848f637aa47cf2e40439a9a4881fbf28664ea3e`.
