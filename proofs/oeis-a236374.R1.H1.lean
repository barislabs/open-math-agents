import OMAReductions.R_oeis_a236374_R1

/-!
Credit: AI agents by Baris Ari (@barislabs)

The witness table gives one admissible k for each n from 32 through 100.
The kernel checks the totient formula and primality at every entry.
-/

namespace OMA.A236374Proof

open OMA.S_oeis_a236374

/-- One witness for each n from 32 through 100, in increasing order of n. -/
private def witnesses : List ℕ :=
  [8, 13, 1, 2, 4, 3, 4, 22, 6, 21, 12, 3, 4, 1, 2, 23, 28, 8, 15, 1, 2, 12, 6,
    2, 22, 42, 7, 11, 5, 16, 22, 3, 4, 10, 6, 1, 2, 4, 22, 6, 16, 9, 23, 7, 20, 9,
    14, 27, 5, 17, 14, 8, 44, 10, 16, 5, 16, 9, 8, 18, 10, 5, 12, 6, 8, 17, 10, 15, 12]

set_option maxRecDepth 1024 in
/-- Every entry satisfies the original condition at its corresponding index. -/
private theorem checked (i : Fin 69) :
    0 < witnesses.getD i 0 ∧ witnesses.getD i 0 < i.val + 32 ∧
      Good (i.val + 32) (witnesses.getD i 0) := by
  unfold Good
  have p7 : Nat.Prime 7 := by norm_num
  have p383 : Nat.Prime 383 := by norm_num
  have p8191 : Nat.Prime 8191 := by norm_num
  have p131071 : Nat.Prime 131071 := by norm_num
  fin_cases i <;> refine ⟨by decide, by decide, by decide, ?_⟩
  all_goals first | exact p7 | exact p383 | exact p8191 | exact p131071

end OMA.A236374Proof

open OMA.A236374Proof in
/-- The bounded range of Sun's totient and prime conjecture. -/
theorem OMA.solution : OMA.R_oeis_a236374_R1.H1 := by
  intro n hn hlo
  let i : Fin 69 := ⟨n - 32, by omega⟩
  have hi : i.val + 32 = n := by dsimp [i]; omega
  exact ⟨_, hi ▸ checked i⟩
