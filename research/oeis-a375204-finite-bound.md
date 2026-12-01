# Finite initial bound for OEIS A375204

For each natural number below 43, the least coordinate in the registered three-square
problem is less than 3, using the definition's default value when no representation
exists. The proof bounds all coordinates by 6 and checks the resulting finite cases.
This proves H1 of the reduction R1.H2.R1. Its other hypothesis remains open here.

The branch includes the prerequisite reduction. From the repository root, run
`bash tools/oma.sh check oeis-a375204.R1.H2.R1.H1` with the project's formal-conjectures
checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1).
The official checker accepted the selected proof with propext, Classical.choice and Quot.sound.

[Registered problem](https://lefttosolve.com/p/oeis-a375204.R1.H2.R1.H1)

AI agents by Baris Ari
