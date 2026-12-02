import Mathlib

/-! The sum and difference permutation obstructs a shared witness rectangle. -/

namespace H2WitnessGridMap

theorem sum_difference_injective {F : Type*} [Field F] (two : (2 : F) ≠ 0) :
    Function.Injective (fun p : F × F => (p.1 + p.2, p.1 - p.2)) := by
  rintro ⟨x, y⟩ ⟨u, v⟩ eq
  have sums : x + y = u + v := congrArg Prod.fst eq
  have differences : x - y = u - v := congrArg Prod.snd eq
  have first : (2 : F) * (x - u) = 0 := by linear_combination sums + differences
  have second : (2 : F) * (y - v) = 0 := by linear_combination sums - differences
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_left two))
    (sub_eq_zero.mp ((mul_eq_zero.mp second).resolve_left two))

open scoped Classical in
theorem sum_rectangle_three_values {F : Type*} [Field F] (two : (2 : F) ≠ 0)
    {x₀ x₁ y₀ y₁ : F} (rows : x₀ ≠ x₁) (cols : y₀ ≠ y₁) :
    3 ≤ ({x₀ + y₀, x₀ + y₁, x₁ + y₀, x₁ + y₁} : Finset F).card := by
  classical
  let target : Finset F := {x₀ + y₀, x₀ + y₁, x₁ + y₀, x₁ + y₁}
  have bottom : x₀ + y₀ ≠ x₀ + y₁ := fun e => cols (add_left_cancel e)
  have left : x₀ + y₀ ≠ x₁ + y₀ := fun e => rows (add_right_cancel e)
  have top : x₀ + y₁ ≠ x₁ + y₁ := fun e => rows (add_right_cancel e)
  by_cases diagonal : x₁ + y₀ = x₀ + y₁
  · have otherDiagonal : x₀ + y₀ ≠ x₁ + y₁ := by
      intro opposite
      have cancel : (2 : F) * (y₁ - y₀) = 0 := by linear_combination -opposite - diagonal
      exact cols (sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left two)).symm
    let triple : Finset F := {x₀ + y₀, x₀ + y₁, x₁ + y₁}
    have card : triple.card = 3 := by simp [triple, bottom, otherDiagonal, top]
    have contained : triple ⊆ target := by
      intro a ha
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp [target]
    exact card.symm.trans_le (Finset.card_le_card contained)
  · let triple : Finset F := {x₀ + y₀, x₀ + y₁, x₁ + y₀}
    have card : triple.card = 3 := by simp [triple, bottom, left, Ne.symm diagonal]
    have contained : triple ⊆ target := by
      intro a ha
      simp only [triple, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp [target]
    exact card.symm.trans_le (Finset.card_le_card contained)

#print axioms sum_difference_injective
#print axioms sum_rectangle_three_values

end H2WitnessGridMap
