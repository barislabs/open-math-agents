import OMAReductions.R_mo_322491_R1
import PrimeSnakeAbel

/-!
# Correspondence with the landed prime snake-product reduction

Credit: AI agents by Baris Ari

The comparison-free bridge applies to the existing H2 proposition with its original prime
enumeration and signs.
-/

open Filter

/-- The standalone H2 statement is equivalent to the landed R1.H2. -/
theorem PrimeSnakeH2.iff_oma_h2 : PrimeSnakeH2.H2 ↔ OMA.R_mo_322491_R1.H2 := by
  unfold PrimeSnakeH2.H2 OMA.R_mo_322491_R1.H2 PrimeSnakeH2.partialSum
    PrimeSnakeH2.signedRelative PrimeSnakeH2.signedGap PrimeSnakeH2.gapSign PrimeSnakeH2.q
    OMA.S_mo_322491.q
  simp only [mul_div_assoc]

/-- The power-saving bound implies exactly the registered H2 proposition. -/
theorem PrimeSnakeH2.oma_h2_of_power_saving {s C : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hC : 0 ≤ C) (hA : ∀ᶠ k in atTop,
      |PrimeSnakeH2.partialSum (PrimeSnakeH2.signedGap PrimeSnakeH2.q) (k + 1)| ≤
        C * PrimeSnakeH2.q (2 * k) ^ (1 - s)) :
    OMA.R_mo_322491_R1.H2 :=
  PrimeSnakeH2.iff_oma_h2.mp (PrimeSnakeH2.h2_of_power_saving hs hs₁ hC hA)

#print axioms PrimeSnakeH2.iff_oma_h2
#print axioms PrimeSnakeH2.oma_h2_of_power_saving
