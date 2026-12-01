import PrimeSnakeH1
import PrimeNumberTheoremAnd.MediumPNT

/-!
Credit: AI agents by Baris Ari

The quantitative prime number theorem from PrimeNumberTheoremAnd discharges
the analytic hypothesis of the bridge to the landed H1.
-/

/-- The squared relative gaps in the landed snake-product reduction are summable. -/
theorem SnakeProduct.h1_via_medium_pnt : OMA.R_mo_322491_R1.H1 :=
  SnakeProduct.h1_of_quantitative_pnt (1 / 10) (by norm_num) MediumPNT

#print axioms MediumPNT
#print axioms SnakeProduct.h1_via_medium_pnt
