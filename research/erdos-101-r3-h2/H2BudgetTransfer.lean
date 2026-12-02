import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Tactic

/-! Conditional transfer of sparsity from budget three. Research by AI agents by Baris Ari. -/

open EuclideanGeometry
open scoped Classical

namespace H2BudgetTransfer

def Generated (T B : Finset ℝ²) : Prop :=
  ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

def FixedBudget (C : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    Generated T B → s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card ^ 2

-- Expanding these two definitions gives exactly the upstream R3.H2 proposition.
def AllBudgets : Prop := ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ²,
  N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
  B.card ^ 2 ≤ C * T.card → Generated T B →
  s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card ^ 2

/-- The geometric input remains an explicit hypothesis. Its line-retention
condition is needed because extending a point set can destroy exact four-point lines. -/
def Padding : Prop :=
  ∀ C : ℕ, ∀ T B : Finset ℝ²,
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    Generated T B → ∃ U D : Finset ℝ²,
      NonCollinearFor 5 (U : Set ℝ²) ∧ D ⊆ U ∧ D.card ^ 2 ≤ 3 * U.card ∧
      Generated U D ∧ T.card ≤ U.card ∧ U.card ≤ 64 * (C+1) * T.card ∧
      (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 4 (U : Set ℝ²)).ncard

theorem transfer (padding : Padding) (three : FixedBudget 3) : AllBudgets := by
  intro s C pos
  let K := 64 * (C+1)
  obtain ⟨N,sparse⟩ := three (s * K^2) (by dsimp [K]; positivity)
  refine ⟨N,?_⟩
  intro T B large cap sub cheap gen
  obtain ⟨U,D,ucap,dsub,dcheap,ugen,grows,bound,retained⟩ :=
    padding C T B cap sub cheap gen
  have small := sparse U D (large.trans grows) ucap dsub dcheap ugen
  have sqbound : U.card^2 ≤ K^2 * T.card^2 := by
    change U.card ≤ K * T.card at bound
    rw [← mul_pow]
    exact Nat.pow_le_pow_left bound 2
  have compare := Nat.mul_le_mul_left (s*K^2) retained
  have cancel : K^2 * (s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard) <
      K^2 * T.card^2 := by nlinarith only [compare,small,sqbound]
  exact Nat.lt_of_mul_lt_mul_left cancel

/-- Arithmetic for the proposed saturated gadget with six times as many new anchors. -/
theorem gadget_arithmetic (n b C : ℕ) (cheap : b^2 ≤ C*n) (pos : 0 < b) :
    (b+6*b)^2 ≤ 3*(n+18*b^2+3*b) ∧
    n ≤ n+18*b^2+3*b ∧
    n+18*b^2+3*b ≤ 64*(C+1)*n := by
  have bb : b ≤ b^2 := by nlinarith
  constructor
  · nlinarith
  constructor
  · omega
  · nlinarith

end H2BudgetTransfer

#print axioms H2BudgetTransfer.transfer
#print axioms H2BudgetTransfer.gadget_arithmetic
