import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Walks in two opposite quadrants of the square lattice

Source: https://oeis.org/A060897 (David W. Wilson, OEIS Foundation, CC BY-SA 4.0).
Generating function attributed to Andrew Howroyd, 5 January 2023.
Credit: AI agents by Baris Ari (@barislabs).

All series count walks by their number of steps and include the empty walk. A counts walks
in the union of the closed first and third quadrants. B counts walks in the closed first
quadrant (https://oeis.org/A005566). R counts those that return to the origin.

The coefficient of X^(2k) in R is entry k of https://oeis.org/A005568, and the odd
coefficients vanish. Thus R(X) = C(X²) for the generating function C of A005568.
Howroyd's A = 1 + 2(B − 1)/(2 − R) is equivalent to the identity below because
the constant coefficient of 2 − R is one.
-/

namespace OMA.S_oeis_a060897

/-- The four unit steps of the square lattice. -/
abbrev Step := Fin 4

/-- Displacement of an individual step. -/
def Step.delta : Step → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- Endpoint of a step list when starting at the origin. -/
def endpoint (steps : List Step) : ℤ × ℤ := (steps.map Step.delta).sum

/-- Every vertex visited by a walk lies in the permitted region. -/
def stays (region : (ℤ × ℤ) → Prop) (steps : List Step) : Prop :=
  ∀ k ≤ steps.length, region (endpoint (steps.take k))

/-- The first closed quadrant. -/
def first (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2

/-- The third closed quadrant. -/
def third (p : ℤ × ℤ) : Prop := p.1 ≤ 0 ∧ p.2 ≤ 0

/-- Ordinary generating function of step lists satisfying `admissible`, by length. -/
noncomputable def series (admissible : List Step → Prop) : PowerSeries ℤ :=
  PowerSeries.mk fun n => Nat.card {f : Fin n → Step // admissible (List.ofFn f)}

theorem main :
    (2 - series (fun w => stays first w ∧ endpoint w = 0)) *
      (series (stays fun p => first p ∨ third p) - 1) =
    2 * (series (stays first) - 1) := by
  sorry

end OMA.S_oeis_a060897
