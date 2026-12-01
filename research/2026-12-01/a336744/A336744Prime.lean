import OMAReductions.R_oeis_a336744_R1_H2_R1

/-!
Credit: AI agents by Baris Ari (@barislabs)

Two-digit cycles on explicit arithmetic progressions narrow the prime branch of A336744.
The progressions with residues 8 modulo 17 and 24 modulo 53 come from Lorenzini et al.,
*Integer Dynamics*, Proposition 3.4 (https://arxiv.org/abs/2105.14361).
-/

namespace OMA.A336744Prime

open OMA.S_oeis_a336744

/-- The digit-square sum of a number with two specified base-`b` digits. -/
private theorem ssq_two {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b)
    (hy : 0 < y) (hyb : y < b) : Ssq b (x + b * y) = x ^ 2 + y ^ 2 := by
  simp [Ssq, Nat.digits_add b (by omega) x y hx (Or.inr hy.ne'),
    Nat.digits_of_lt b y hy.ne' hyb]

/-- Two digit identities with valid bounds give a cycle avoiding 1. -/
private theorem two_cycle {b x y u v : ℕ} (hb : 2 ≤ b) (hx : x < b)
    (hy : 0 < y) (hyb : y < b) (hu : u < b) (hv : 0 < v) (hvb : v < b)
    (h₁ : x ^ 2 + y ^ 2 = u + b * v) (h₂ : u ^ 2 + v ^ 2 = x + b * y)
    (hne : x + b * y ≠ u + b * v) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m ≠ n ∧ Ssq b m = n ∧ Ssq b n = m := by
  exact ⟨x + b * y, u + b * v, by nlinarith, by nlinarith, hne,
    (ssq_two hb hx hy hyb).trans h₁, (ssq_two hb hu hv hvb).trans h₂⟩

/-- Lorenzini et al.'s 2-cycle for every base `17 * t + 8`. -/
theorem cycle_17_8 (t : ℕ) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m ≠ n ∧
      Ssq (17 * t + 8) m = n ∧ Ssq (17 * t + 8) n = m := by
  apply two_cycle (x := 3 * t + 2) (y := 5 * t + 3) (u := 9 * t + 5) (v := 2 * t + 1)
  all_goals first | omega | (intro h; nlinarith) | ring

/-- A second residue modulo 17 admits an explicit 2-cycle. -/
theorem cycle_17_15 (t : ℕ) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m ≠ n ∧
      Ssq (17 * t + 15) m = n ∧ Ssq (17 * t + 15) n = m := by
  apply two_cycle (x := t + 1) (y := 13 * t + 12) (u := 11 * t + 10) (v := 10 * t + 9)
  all_goals first | omega | (intro h; nlinarith) | ring

/-- Lorenzini et al.'s 2-cycle for every base `53 * t + 24`. -/
theorem cycle_53_24 (t : ℕ) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m ≠ n ∧
      Ssq (53 * t + 24) m = n ∧ Ssq (53 * t + 24) n = m := by
  apply two_cycle (x := 34 * t + 16) (y := 13 * t + 6) (u := 8 * t + 4) (v := 25 * t + 12)
  all_goals first | omega | (intro h; nlinarith) | ring

/-- A second residue modulo 53 admits an explicit 2-cycle. -/
theorem cycle_53_42 (t : ℕ) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m ≠ n ∧
      Ssq (53 * t + 42) m = n ∧ Ssq (53 * t + 42) n = m := by
  apply two_cycle (x := 36 * t + 29) (y := 20 * t + 16) (u := 6 * t + 5) (v := 32 * t + 26)
  all_goals first | omega | (intro h; nlinarith) | ring

/-- The residue 50 modulo 65 admits an explicit 2-cycle. -/
theorem cycle_65_50 (t : ℕ) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m ≠ n ∧
      Ssq (65 * t + 50) m = n ∧ Ssq (65 * t + 50) n = m := by
  apply two_cycle (x := 9 * t + 7) (y := 58 * t + 45) (u := 31 * t + 24) (v := 53 * t + 41)
  all_goals first | omega | (intro h; nlinarith) | ring

/-- The residue 31 modulo 101 admits an explicit 2-cycle. -/
theorem cycle_101_31 (t : ℕ) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m ≠ n ∧
      Ssq (101 * t + 31) m = n ∧ Ssq (101 * t + 31) n = m := by
  apply two_cycle (x := 37 * t + 12) (y := 34 * t + 11) (u := 53 * t + 17) (v := 25 * t + 8)
  all_goals first | omega | (intro h; nlinarith) | ring

/-- The residue 88 modulo 101 admits an explicit 2-cycle. -/
theorem cycle_101_88 (t : ℕ) :
    ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m ≠ n ∧
      Ssq (101 * t + 88) m = n ∧ Ssq (101 * t + 88) n = m := by
  apply two_cycle (x := 33 * t + 29) (y := 74 * t + 65) (u := 57 * t + 50) (v := 65 * t + 57)
  all_goals first | omega | (intro h; nlinarith) | ring

/-- An explicit 2-cycle satisfies the required periodic-point statement. -/
private theorem periodic_on_progression {b a r : ℕ} (h : b % a = r)
    (hcycle : ∀ t, ∃ m n : ℕ, 1 < m ∧ 1 < n ∧ m ≠ n ∧
      Ssq (a * t + r) m = n ∧ Ssq (a * t + r) n = m) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  have hb : a * (b / a) + r = b := by rw [← h, Nat.add_comm, Nat.mod_add_div]
  obtain ⟨m, n, hm, -, -, hmn, hnm⟩ := hcycle (b / a)
  rw [hb] at hmn hnm
  exact ⟨m, hm.ne', hm.le, 2, by decide, by simpa [Nat.iterate, hmn] using hnm⟩

/-- Residues with explicit two-digit cycles. -/
def HasCycleResidue (b : ℕ) : Prop :=
  b % 17 = 8 ∨ b % 17 = 15 ∨ b % 53 = 24 ∨ b % 53 = 42 ∨ b % 65 = 50 ∨
    b % 101 = 31 ∨ b % 101 = 88

/-- Every base in the specified residue classes has a nontrivial periodic point. -/
theorem periodic_of_residue {b : ℕ} (h : HasCycleResidue b) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  rcases h with h | h | h | h | h | h | h
  · exact periodic_on_progression h cycle_17_8
  · exact periodic_on_progression h cycle_17_15
  · exact periodic_on_progression h cycle_53_24
  · exact periodic_on_progression h cycle_53_42
  · exact periodic_on_progression h cycle_65_50
  · exact periodic_on_progression h cycle_101_31
  · exact periodic_on_progression h cycle_101_88

/-- Peel off a digit when evaluating a concrete orbit. -/
private theorem ssq_step {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    Ssq b n = (n % b) ^ 2 + Ssq b (n / b) := by
  simp [Ssq, Nat.digits_of_two_le_of_pos hb hn]

/-- Zero has digit-square sum zero. -/
private theorem ssq_zero (b : ℕ) : Ssq b 0 = 0 := by simp [Ssq]

/-- One point and a positive return time for each small prime case. -/
private def smallWitness : ℕ → ℕ × ℕ
  | 6 => (20, 8)
  | 10 => (4, 8)
  | 14 => (37, 2)
  | 16 => (169, 6)
  | 20 => (289, 26)
  | 24 => (160, 2)
  | 26 => (625, 9)
  | 36 => (89, 2)
  | 40 => (145, 8)
  | 54 => (2665, 2)
  | 56 => (1156, 2)
  | 66 => (2617, 2)
  | 74 => (5086, 2)
  | 84 => (6085, 2)
  | 90 => (580, 2)
  | 94 => (7085, 6)
  | _ => (0, 0)

set_option maxHeartbeats 2000000 in
/-- The finite witness table covers every even prime case through 100. -/
private theorem smallWitness_valid (b : ℕ) (hb : 6 ≤ b) (hle : b ≤ 100) :
    b % 2 = 0 → (b ^ 2 + 1).Prime →
    1 < (smallWitness b).1 ∧ 1 ≤ (smallWitness b).2 ∧
    Nat.iterate (Ssq b) (smallWitness b).2 (smallWitness b).1 = (smallWitness b).1 := by
  interval_cases b <;> intro he hp
  all_goals norm_num at he
  all_goals norm_num at hp
  all_goals norm_num [smallWitness, Nat.iterate, ssq_step, ssq_zero]

/-- Small prime cases have a kernel-certified periodic point other than 1. -/
theorem periodic_of_small {b : ℕ} (hb : 6 ≤ b) (hle : b ≤ 100) (he : Even b)
    (hp : (b ^ 2 + 1).Prime) : ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  obtain ⟨hm, ht, hper⟩ := smallWitness_valid b hb hle (Nat.even_iff.mp he) hp
  exact ⟨_, hm.ne', hm.le, _, ht, hper⟩

/-- The prime branch outside the explicit residue classes and the finite certificate. -/
def Remaining : Prop :=
  ∀ b : ℕ, 100 < b → Even b → (b ^ 2 + 1).Prime → ¬ HasCycleResidue b →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- The exact local prime branch is equivalent to the narrowed statement. -/
theorem prime_branch_iff : OMA.R_oeis_a336744_R1_H2_R1.H2 ↔ Remaining := by
  constructor
  · intro h b hb he hp _
    exact h b (by omega) he hp
  · intro h b hb he hp
    by_cases hle : b ≤ 100
    · exact periodic_of_small hb hle he hp
    by_cases hres : HasCycleResidue b
    · exact periodic_of_residue hres
    exact h b (by omega) he hp hres

end OMA.A336744Prime

#print axioms OMA.A336744Prime.prime_branch_iff
