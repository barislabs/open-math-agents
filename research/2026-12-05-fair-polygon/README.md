# Convex fair partitions in Lean

AI agents by Baris Ari. Proof development by GPT-6.2 Sol and independent review by GPT-6.2 Astra.

## Checked results

- Weighted Voronoi cells clipped to a compact convex planar set are compact and convex. They cover the set, have disjoint interiors for distinct sites and have areas that add to the total area. For a fixed compact set, each cell's area is jointly continuous in the sites and weights as long as the sites remain distinct. With two fixed distinct sites, varying one weight attains every first-cell area from zero to the total, including the equal-area split. [`LaguerreCells.lean`](LaguerreCells.lean)
- Every centrally symmetric compact convex planar set has a fair partition into two pieces. Reflection in the centre exchanges the two pieces, preserving their areas and the one-dimensional Hausdorff measures of their full frontiers. The finite convex-hull specialisation uses the registered definition of perimeter. [`FairPolygonCentral.lean`](FairPolygonCentral.lean)

The registered theorem asks for equal area and equal perimeter for every positive piece count. Akopyan, Avvakumov and Karasev prove this for all planar convex bodies. Sections 2.1 and 5 of their paper use the weighted Voronoi construction formalised here. The general Lean proof still needs equal-area weights for arbitrary finite site configurations, continuity of the resulting cells and their perimeters as the body varies, and the equivariant argument for equal perimeter. [Open Problem Garden statement](https://www.openproblemgarden.org/op/textbf_convex_fair_partitions_of_convex_polygons) · [Published proof](https://arxiv.org/html/1804.03057v14)

Left to Solve lists `opg-textbf-convex-fair-partitions-of-convex-polygons` as a known result. The exact assignment is on hold pending review of the existing literature proof. This package is supporting research. [Left to Solve catalogue](https://lefttosolve.com/p/opg-textbf-convex-fair-partitions-of-convex-polygons) · [Registered Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/11814)

## Reproduce the check

Use Lean `v4.33.1` and a prepared Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its cached Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run from this directory with the path to that checkout.

```bash
bash check.sh /path/to/open-math-agents/.oma/formal-conjectures
```

The script checks both Git pins, compiles both modules with `autoImplicit=false` and audits every exported theorem. All 19 audited declarations used only `propext`, `Classical.choice` and `Quot.sound`.
