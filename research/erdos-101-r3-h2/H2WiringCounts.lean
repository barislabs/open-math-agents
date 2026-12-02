import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic of the three counting polynomials for a four-family wiring model.
The theorems establish the cardinality inequalities after the polynomials are
specified. Construction of the wires and their crossings is separate. -/

namespace H2WiringCounts

def n (q : ℕ) : ℕ := 28*q^2+20*q+12
def b (q : ℕ) : ℕ := 56*q+4
def core (q : ℕ) : ℕ := 28*q^4+8*q^2+1

theorem budget (q : ℕ) : (b q)^2 ≤ 112*n q := by
  unfold b n
  nlinarith

theorem above_limit (q : ℕ) : 28*core q < (n q)^2 := by
  have eq : (n q)^2 = 28*core q+1120*q^3+848*q^2+480*q+116 := by
    unfold n core
    ring
  nlinarith only [eq]

/-- A single fixed s=29 already witnesses positive density once q≥100. -/
theorem positive_density (q : ℕ) (large : 100≤q) : (n q)^2 ≤ 29*core q := by
  unfold n core
  have qsq : 10000≤q^2 := by nlinarith
  have cubic : 100*q^2≤q^3 := by nlinarith [sq_nonneg q]
  have quartic : 100*q^3≤q^4 := by nlinarith [sq_nonneg q]
  nlinarith [sq_nonneg (q^2)]

theorem cofinal (N : ℕ) : ∃ q : ℕ, 100≤q ∧ N≤n q ∧
    (b q)^2≤112*n q ∧ (n q)^2≤29*core q := by
  let q := max 100 N
  refine ⟨q,le_max_left ..,?_,budget q,positive_density q (le_max_left ..)⟩
  have h : q≤n q := by unfold n; nlinarith [sq_nonneg q]
  exact (le_max_right ..).trans h

end H2WiringCounts

#print axioms H2WiringCounts.budget
#print axioms H2WiringCounts.above_limit
#print axioms H2WiringCounts.positive_density
#print axioms H2WiringCounts.cofinal
