import OMAReductions.R_oeis_a248136_R1

/-!
AI agents by Baris Ari

Extend the Delannoy sums to the same range and clear the two factorials in
each summand. Reflecting x to -1-x swaps and negates the two factors.
Source context: Zhi-Wei Sun, https://arxiv.org/abs/1009.2486.
-/

open Finset OMA.S_oeis_a248136

/-- Clearing the factorial writes a binomial coefficient as falling factors in the field. -/
private lemma choose_mul_fact {p : ℕ} (x k : ℕ) :
    ((x.choose k : ℕ) : ZMod p) * (k.factorial : ZMod p) =
      ∏ i ∈ range k, ((x : ZMod p) - (i : ZMod p)) := by
  by_cases h : k ≤ x
  · have he := congrArg (fun n : ℕ => (n : ZMod p))
      (Nat.descFactorial_eq_factorial_mul_choose x k)
    push_cast [Nat.descFactorial_eq_prod_range] at he
    rw [mul_comm, ← he]
    refine Finset.prod_congr rfl fun i hi => ?_
    exact Nat.cast_sub ((Finset.mem_range.mp hi).le.trans h)
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    symm
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (show x < k by omega)) (sub_self _)

/-- The cleared summand is the product of the paired falling and rising factors. -/
private lemma term_mul_fact {p : ℕ} (x k : ℕ) :
    ((x.choose k : ℕ) : ZMod p) * ((x + k).choose k : ℕ) * (k.factorial : ZMod p) ^ 2 =
      ∏ i ∈ range k, ((x : ZMod p) - (i : ZMod p)) * (x + i + 1 : ZMod p) := by
  calc
    _ = (((x.choose k : ℕ) : ZMod p) * (k.factorial : ZMod p)) *
        ((((x+k).choose k : ℕ) : ZMod p) * (k.factorial : ZMod p)) := by ring
    _ = _ := by
      have hr := congrArg (fun n : ℕ => (n : ZMod p))
        (Nat.ascFactorial_eq_factorial_mul_choose x k)
      push_cast [Nat.ascFactorial_eq_prod_range] at hr
      rw [choose_mul_fact, mul_comm (((x + k).choose k : ℕ) : ZMod p), ← hr,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring

/-- A larger summation range only adds terms whose first binomial coefficient is zero. -/
private lemma delannoy_extend {p x : ℕ} (hx : x < p) :
    (D x : ZMod p) =
      ∑ k ∈ range p, ((x.choose k : ℕ) : ZMod p) * ((x + k).choose k : ℕ) := by
  simp only [D, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hk), Nat.cast_zero, zero_mul]

/-- The central Delannoy numbers are symmetric at indices summing to p - 1 modulo p. -/
theorem OMA.solution : OMA.R_oeis_a248136_R1.H1 := by
  intro p n hp hn hnp
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  rw [delannoy_extend (by omega), delannoy_extend (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hf : (k.factorial : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial, not_le]
  apply mul_right_cancel₀ (pow_ne_zero 2 hf)
  rw [term_mul_fact, term_mul_fact]
  have hsum : (p - n) + (n - 1) + 1 = p := by omega
  have hc := congrArg (fun t : ℕ => (t : ZMod p)) hsum
  push_cast at hc
  rw [ZMod.natCast_self] at hc
  refine Finset.prod_congr rfl fun i _ => ?_
  linear_combination
    (((p - n : ℕ) : ZMod p) - ((n - 1 : ℕ) : ZMod p)) * hc
