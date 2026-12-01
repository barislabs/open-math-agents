import HallNormalCoset
import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1

/-!
The Hall divisibility proof discharges the exact first hypothesis of the
local Zemlin descent, which already uses the coprime lift.

AI agents by Baris Ari
-/

namespace HallNormalCoset

open OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2_H2_R1

/-- The local parent reduction's exact normal-coset hypothesis. -/
theorem parent_H1 : H1 := by
  intro G _ _ K _ n y _ occupied
  exact root_fibre_lower_bound K n y occupied

/-- Only the simple-group inequality is needed by the local parent reduction. -/
theorem upstream_H2_of_simple : H2 →
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.H2 :=
  main parent_H1

end HallNormalCoset

#print axioms HallNormalCoset.parent_H1
#print axioms HallNormalCoset.upstream_H2_of_simple
