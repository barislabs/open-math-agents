import MultiPathCount

/-!
# Exact correlation gaps for a union of paths

With the marked paths removed, let A count choices leaving every remaining
path incomplete and B count choices that keep exactly one whole. The
same-path count is affine with slope A+B and intercept A. The two-path count
is (A+B)xy + A(x+y). Their determinants give the exact gaps, including
when forcing edges leaves no free edge on some paths.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace MultiPathForests

open Set SimpleGraph OMA.S_opg_negative_association_in_uniform_forests
open scoped BigOperators

variable {I E : Type*} [DecidableEq I]

/-- The number of nonempty omission sets, expressed in the integers. -/
noncomputable def incomplete (D : Set E) : ℤ := 2 ^ D.ncard - 1

/-- With finite free edges, a path has a nonempty omission choice precisely when it is free. -/
lemma incomplete_pos_iff [Finite E] (D : Set E) : 0 < incomplete D ↔ D.Nonempty := by
  unfold incomplete
  by_cases hn : D.ncard = 0
  · simp [hn, ← Set.ncard_pos (Set.toFinite D)]
  · rw [sub_pos, one_lt_pow_iff_of_nonneg (by decide : (0 : ℤ) ≤ 2) hn,
      ← Set.ncard_pos (Set.toFinite D)]
    exact iff_of_true (by decide) (Nat.pos_of_ne_zero hn)

/-- An incomplete-choice count never uses a negative integer. -/
lemma incomplete_nonneg (D : Set E) : 0 ≤ incomplete D := by
  exact sub_nonneg.mpr (one_le_pow₀ (by decide))

/-- An empty free edge set provides no nonempty omission choice. -/
@[simp] lemma incomplete_empty : incomplete (∅ : Set E) = 0 := by
  simp [incomplete]

/-- Forcing one free edge halves the power of two before subtracting the whole choice. -/
private lemma incomplete_step [Finite E] {D : Set E} {e : E} (he : e ∈ D) :
    incomplete D = 2 * incomplete (D \ {e}) + 1 := by
  unfold incomplete
  rw [← Set.ncard_sdiff_singleton_add_one he, pow_succ]
  ring

/-- Choices omitting an edge on every path in the index set. -/
def allIncomplete (t : Finset I) (b : I → ℤ) : ℤ := ∏ i ∈ t, b i

/-- Choices that keep exactly one of the indexed paths whole. -/
def oneWhole (t : Finset I) (b : I → ℤ) : ℤ := ∑ i ∈ t, allIncomplete (t.erase i) b

/-- The total number of admissible choices in the given index set. -/
def total (t : Finset I) (b : I → ℤ) : ℤ := allIncomplete t b + oneWhole t b

/-- The two count terms only depend on the weights of indices in the given set. -/
private lemma count_congr {t : Finset I} {b c : I → ℤ} (h : ∀ i ∈ t, b i = c i) :
    allIncomplete t b = allIncomplete t c ∧ oneWhole t b = oneWhole t c := by
  exact ⟨Finset.prod_congr rfl h, Finset.sum_congr rfl fun _ _ =>
    Finset.prod_congr rfl fun i hi => h i (Finset.mem_of_mem_erase hi)⟩

/-- Inserting a path multiplies the old total, or leaves every old path incomplete. -/
private lemma total_insert {t : Finset I} {i : I} (hi : i ∉ t) (b : I → ℤ) :
    total (insert i t) b = total t b * b i + allIncomplete t b := by
  have ht : ∀ j ∈ t, allIncomplete ((insert i t).erase j) b =
      b i * allIncomplete (t.erase j) b := by
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have hie : i ∉ t.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    simp only [Finset.erase_insert_of_ne hji.symm, allIncomplete, Finset.prod_insert hie]
  unfold total oneWhole
  rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.sum_congr rfl ht, ← Finset.mul_sum]
  simp only [allIncomplete, Finset.prod_insert hi]
  ring

/-- Evaluating the two distinguished paths leaves a bilinear polynomial. -/
private lemma total_insert_pair {t : Finset I} {i j : I} (hij : i ≠ j)
    (hi : i ∉ t) (hj : j ∉ t) (b : I → ℤ) :
    total (insert i (insert j t)) b =
      total t b * b i * b j + allIncomplete t b * (b i + b j) := by
  rw [total_insert (by simpa [hij] using hi), total_insert hj]
  simp only [allIncomplete, Finset.prod_insert hj]
  ring

/-- Same-path gap after replacing its incomplete weights by x, 2x+1 and 4x+3. -/
private lemma affine_gap (A B x : ℤ) :
    ((A + B) * (2 * x + 1) + A)^2 -
      ((A + B) * x + A) * ((A + B) * (4 * x + 3) + A) =
      (x + 1) * (A + B) * B := by ring

/-- Different-path gap after replacing each marked path's weight independently. -/
private lemma bilinear_gap (U A x y : ℤ) :
    (U * x * (2 * y + 1) + A * (x + (2 * y + 1))) *
      (U * (2 * x + 1) * y + A * ((2 * x + 1) + y)) -
    (U * x * y + A * (x + y)) *
      (U * (2 * x + 1) * (2 * y + 1) + A * ((2 * x + 1) + (2 * y + 1))) =
      (x + 1) * (y + 1) * A^2 := by ring

namespace Presentation

variable {V : Type*} {G : SimpleGraph V} {u v : V} (P : Presentation I G u v)
variable [Fintype I] [Finite V]

/-- The weight of a path after forcing the edges of S. -/
noncomputable def weights (S : Set (Sym2 V)) (i : I) : ℤ := incomplete (P.edges i \ S)

/-- The integer form of the exact forest count. -/
private lemma numForests_eq_total {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (numForests G S : ℤ) = total Finset.univ (P.weights S) := by
  rw [P.numForests_eq hS]
  simp only [total, oneWhole, allIncomplete, weights, incomplete]
  push_cast [Nat.cast_sub (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))]
  rfl

omit [DecidableEq I] [Fintype I] [Finite V] in
/-- A mark from a different path cannot affect this path's choices. -/
private lemma not_mem_other {i j : I} (hne : i ≠ j) {e : Sym2 V} (he : e ∈ P.edges j) :
    e ∉ P.edges i := fun h => Set.disjoint_left.mp (P.disjoint_edges hne) h he

omit [DecidableEq I] [Fintype I] [Finite V] in
/-- Forcing a mark outside a path leaves the weight unchanged. -/
private lemma weights_insert_of_notMem {i : I} {e : Sym2 V} {S : Set (Sym2 V)}
    (he : e ∉ P.edges i) : P.weights (insert e S) i = P.weights S i := by
  rw [weights, Set.sdiff_insert_of_notMem he]
  rfl

omit [DecidableEq I] [Fintype I] in
/-- The weight recurrence holds whenever the newly marked edge is free. -/
private lemma weights_step {i : I} {e : Sym2 V} {S : Set (Sym2 V)}
    (he : e ∈ P.edges i) (hS : e ∉ S) :
    P.weights S i = 2 * P.weights (insert e S) i + 1 := by
  unfold weights
  rw [← Set.union_singleton, ← Set.sdiff_sdiff]
  exact incomplete_step ⟨he, hS⟩

/-- The cross-product gap for the uniform forest counts with S forced. -/
noncomputable def gap (G : SimpleGraph V) (S : Set (Sym2 V)) (e f : Sym2 V) : ℤ :=
  (numForests G (insert e S) : ℤ) * numForests G (insert f S) -
    (numForests G (insert e (insert f S)) : ℤ) * numForests G S

/-- The exact same-path gap, even when one or more other paths have no free edge. -/
theorem gap_same {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet)
    {i : I} {e f : Sym2 V} (he : e ∈ P.edges i) (hf : f ∈ P.edges i)
    (heS : e ∉ S) (hfS : f ∉ S) (hef : e ≠ f) :
    let t := Finset.univ.erase i
    let x := P.weights (insert e (insert f S)) i
    gap G S e f = (x + 1) * total t (P.weights S) * oneWhole t (P.weights S) := by
  classical
  dsimp only
  let t := Finset.univ.erase i
  let x := P.weights (insert e (insert f S)) i
  have heG := P.edges_subset i he
  have hfG := P.edges_subset i hf
  have hN (T : Set (Sym2 V)) (hT : T ⊆ G.edgeSet)
      (h : ∀ j ∈ t, P.weights T j = P.weights S j) :
      (numForests G T : ℤ) = total t (P.weights S) * P.weights T i +
        allIncomplete t (P.weights S) := by
    rw [P.numForests_eq_total hT, ← Finset.insert_erase (Finset.mem_univ i),
      total_insert (Finset.notMem_erase _ _)]
    have ⟨hA, hB⟩ := count_congr h
    rw [total, hA, hB]
    rfl
  have heq j (hj : j ∈ t) : P.weights (insert e S) j = P.weights S j :=
    P.weights_insert_of_notMem (P.not_mem_other (Finset.ne_of_mem_erase hj) he)
  have hfq j (hj : j ∈ t) : P.weights (insert f S) j = P.weights S j :=
    P.weights_insert_of_notMem (P.not_mem_other (Finset.ne_of_mem_erase hj) hf)
  have hbq j (hj : j ∈ t) : P.weights (insert e (insert f S)) j = P.weights S j :=
    (P.weights_insert_of_notMem
      (P.not_mem_other (Finset.ne_of_mem_erase hj) he)).trans (hfq j hj)
  have hfx : P.weights (insert f S) i = 2 * x + 1 :=
    P.weights_step he (by simp [hef, heS])
  have hex : P.weights (insert e S) i = 2 * x + 1 := by
    rw [P.weights_step hf (by simp [hef.symm, hfS]), Set.insert_comm f e]
  have hbase : P.weights S i = 4 * x + 3 := by
    rw [P.weights_step he heS, hex]
    ring
  unfold gap
  rw [hN _ (Set.insert_subset heG hS) heq, hN _ (Set.insert_subset hfG hS) hfq,
    hN _ (Set.insert_subset heG (Set.insert_subset hfG hS)) hbq,
    hN _ hS (fun _ _ => rfl), hex, hfx, hbase, ← pow_two]
  exact affine_gap _ _ _

/-- The exact different-path gap, with a zero gap if another path is forced whole. -/
theorem gap_different {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet)
    {i j : I} (hij : i ≠ j) {e f : Sym2 V} (he : e ∈ P.edges i) (hf : f ∈ P.edges j)
    (heS : e ∉ S) (hfS : f ∉ S) :
    let t := (Finset.univ.erase i).erase j
    let x := P.weights (insert e S) i
    let y := P.weights (insert f S) j
    gap G S e f = (x + 1) * (y + 1) * (allIncomplete t (P.weights S))^2 := by
  classical
  dsimp only
  let t := (Finset.univ.erase i).erase j
  let x := P.weights (insert e S) i
  let y := P.weights (insert f S) j
  have heG := P.edges_subset i he
  have hfG := P.edges_subset j hf
  have hi : i ∉ t := fun h => Finset.notMem_erase i _ (Finset.mem_of_mem_erase h)
  have hj : j ∉ t := Finset.notMem_erase _ _
  have hu : insert i (insert j t) = Finset.univ := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.insert_erase (Finset.mem_univ i)]
  have hN (T : Set (Sym2 V)) (hT : T ⊆ G.edgeSet)
      (h : ∀ k ∈ t, P.weights T k = P.weights S k) :
      (numForests G T : ℤ) = total t (P.weights S) * P.weights T i * P.weights T j +
        allIncomplete t (P.weights S) * (P.weights T i + P.weights T j) := by
    rw [P.numForests_eq_total hT, ← hu, total_insert_pair hij hi hj]
    have ⟨hA, hB⟩ := count_congr h
    rw [total, hA, hB]
    rfl
  have heq k (hk : k ∈ t) : P.weights (insert e S) k = P.weights S k :=
    P.weights_insert_of_notMem
      (P.not_mem_other (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) he)
  have hfq k (hk : k ∈ t) : P.weights (insert f S) k = P.weights S k :=
    P.weights_insert_of_notMem (P.not_mem_other (Finset.ne_of_mem_erase hk) hf)
  have hbq k (hk : k ∈ t) : P.weights (insert e (insert f S)) k = P.weights S k :=
    (P.weights_insert_of_notMem (P.not_mem_other
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) he)).trans (hfq k hk)
  have hj_e (T : Set (Sym2 V)) : P.weights (insert e T) j = P.weights T j :=
    P.weights_insert_of_notMem (P.not_mem_other hij.symm he)
  have hi_f (T : Set (Sym2 V)) : P.weights (insert f T) i = P.weights T i :=
    P.weights_insert_of_notMem (P.not_mem_other hij hf)
  have hbi : P.weights (insert e (insert f S)) i = x := by
    rw [Set.insert_comm e f, hi_f]
  unfold gap
  rw [hN _ (Set.insert_subset heG hS) heq, hN _ (Set.insert_subset hfG hS) hfq,
    hN _ (Set.insert_subset heG (Set.insert_subset hfG hS)) hbq,
    hN _ hS (fun _ _ => rfl), hbi, hj_e, hj_e, hi_f,
    P.weights_step he heS, P.weights_step hf hfS]
  exact bilinear_gap _ _ _ _

omit [Fintype I] in
/-- The product is positive exactly when each indexed path still has free edges. -/
private lemma allIncomplete_pos_iff (t : Finset I) (S : Set (Sym2 V)) :
    0 < allIncomplete t (P.weights S) ↔ ∀ k ∈ t, (P.edges k \ S).Nonempty := by
  classical
  constructor
  · intro h k hk
    rw [← incomplete_pos_iff]
    by_contra! hz
    have hzero : P.weights S k = 0 := le_antisymm hz (incomplete_nonneg _)
    rw [allIncomplete, ← Finset.prod_erase_mul _ _ hk, hzero, mul_zero] at h
    exact (lt_irrefl 0 h)
  · intro h
    exact Finset.prod_pos fun k hk => (incomplete_pos_iff _).mpr (h k hk)

/-- With both marks on one path, a choice keeping some other path whole must exist. -/
theorem gap_same_pos_iff {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet)
    {i : I} {e f : Sym2 V} (he : e ∈ P.edges i) (hf : f ∈ P.edges i)
    (heS : e ∉ S) (hfS : f ∉ S) (hef : e ≠ f) :
    0 < gap G S e f ↔
      ∃ k ∈ Finset.univ.erase i, ∀ l ∈ (Finset.univ.erase i).erase k,
        (P.edges l \ S).Nonempty := by
  classical
  let t := Finset.univ.erase i
  have hA : 0 ≤ allIncomplete t (P.weights S) :=
    Finset.prod_nonneg fun _ _ => incomplete_nonneg _
  have hB (k : I) : 0 ≤ allIncomplete (t.erase k) (P.weights S) :=
    Finset.prod_nonneg fun _ _ => incomplete_nonneg _
  have hsum : 0 ≤ oneWhole t (P.weights S) := Finset.sum_nonneg fun k _ => hB k
  have hx : 0 < P.weights (insert e (insert f S)) i + 1 :=
    add_pos_of_nonneg_of_pos (incomplete_nonneg _) zero_lt_one
  rw [P.gap_same hS he hf heS hfS hef]
  change 0 < (_ * total t (P.weights S)) * oneWhole t (P.weights S) ↔ _
  rw [mul_assoc, mul_pos_iff_of_pos_left hx]
  have hprod : 0 < total t (P.weights S) * oneWhole t (P.weights S) ↔
      0 < oneWhole t (P.weights S) := by
    unfold total
    constructor
    · intro hp
      by_contra! hn
      rw [le_antisymm hn hsum, mul_zero] at hp
      exact lt_irrefl 0 hp
    · intro hp
      exact mul_pos (add_pos_of_nonneg_of_pos hA hp) hp
  rw [hprod, oneWhole, Finset.sum_pos_iff_of_nonneg (fun k _ => hB k)]
  simp only [t, P.allIncomplete_pos_iff]

/-- For marks on different paths, strictness requires a free edge on every other path. -/
theorem gap_different_pos_iff {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet)
    {i j : I} (hij : i ≠ j) {e f : Sym2 V} (he : e ∈ P.edges i) (hf : f ∈ P.edges j)
    (heS : e ∉ S) (hfS : f ∉ S) :
    0 < gap G S e f ↔ ∀ k ∈ (Finset.univ.erase i).erase j, (P.edges k \ S).Nonempty := by
  classical
  let t := (Finset.univ.erase i).erase j
  have hA : 0 ≤ allIncomplete t (P.weights S) :=
    Finset.prod_nonneg fun _ _ => incomplete_nonneg _
  have hx : 0 < P.weights (insert e S) i + 1 :=
    add_pos_of_nonneg_of_pos (incomplete_nonneg _) zero_lt_one
  have hy : 0 < P.weights (insert f S) j + 1 :=
    add_pos_of_nonneg_of_pos (incomplete_nonneg _) zero_lt_one
  rw [P.gap_different hS hij he hf heS hfS, mul_pos_iff_of_pos_left (mul_pos hx hy), sq_pos_iff,
    ← hA.lt_iff_ne', P.allIncomplete_pos_iff]

omit [DecidableEq I] in
/-- Forcing existing marks gives equality, and every distinct free pair has a nonnegative gap. -/
theorem gap_nonneg (P : Presentation I G u v) {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet)
    {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    0 ≤ gap G S e f := by
  classical
  by_cases heS : e ∈ S
  · have he' : e ∈ insert f S := Set.mem_insert_of_mem _ heS
    simp [gap, Set.insert_eq_of_mem heS, Set.insert_eq_of_mem he', mul_comm]
  by_cases hfS : f ∈ S
  · simp [gap, Set.insert_eq_of_mem hfS]
  obtain ⟨i, hi⟩ := P.cover he
  obtain ⟨j, hj⟩ := P.cover hf
  by_cases hij : i = j
  · subst j
    rw [P.gap_same hS hi hj heS hfS hef]
    have hA : 0 ≤ allIncomplete (Finset.univ.erase i) (P.weights S) :=
      Finset.prod_nonneg fun _ _ => incomplete_nonneg _
    have hB : 0 ≤ oneWhole (Finset.univ.erase i) (P.weights S) :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => incomplete_nonneg _
    have hx : 0 ≤ P.weights (insert e (insert f S)) i := incomplete_nonneg _
    unfold total
    positivity
  · rw [P.gap_different hS hij hi hj heS hfS]
    have hx : 0 ≤ P.weights (insert e S) i := incomplete_nonneg _
    have hy : 0 ≤ P.weights (insert f S) j := incomplete_nonneg _
    positivity

omit [DecidableEq I] in
/-- A single path gives equality, including when it contains both marks. -/
theorem gap_single_path (P : Presentation I G u v) [Subsingleton I]
    {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet)
    {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (heS : e ∉ S) (hfS : f ∉ S) (hef : e ≠ f) :
    gap G S e f = 0 := by
  classical
  obtain ⟨i, hi⟩ := P.cover he
  obtain ⟨j, hj⟩ := P.cover hf
  cases Subsingleton.elim i j
  have h : Finset.univ.erase i = ∅ := by
    ext k
    simp [Subsingleton.elim k i]
  simp [P.gap_same hS hi hj heS hfS hef, h, oneWhole]

omit [DecidableEq I] in
/-- With at least two paths, each distinct unforced edge pair is strictly negatively correlated. -/
theorem graph_lt (P : Presentation I G u v) [Nontrivial I] {e f : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    numForests G {e, f} * numForests G ∅ < numForests G {e} * numForests G {f} := by
  classical
  obtain ⟨i, hi⟩ := P.cover he
  obtain ⟨j, hj⟩ := P.cover hf
  have hgap : 0 < gap G ∅ e f := by
    by_cases hij : i = j
    · subst j
      obtain ⟨k, hk⟩ := exists_ne i
      refine (P.gap_same_pos_iff (Set.empty_subset _) hi hj (by simp) (by simp) hef).mpr ?_
      exact ⟨k, by simp [hk], fun l _ => by simpa using P.edges_nonempty l⟩
    · exact (P.gap_different_pos_iff (Set.empty_subset _) hij
        hi hj (by simp) (by simp)).mpr fun k _ => by simpa using P.edges_nonempty k
  unfold gap at hgap
  rw [sub_pos] at hgap
  simp only [insert_empty_eq] at hgap
  exact_mod_cast hgap

end Presentation
end MultiPathForests

#print axioms MultiPathForests.Presentation.gap_same
#print axioms MultiPathForests.Presentation.gap_different
#print axioms MultiPathForests.Presentation.gap_same_pos_iff
#print axioms MultiPathForests.Presentation.gap_different_pos_iff
#print axioms MultiPathForests.Presentation.gap_nonneg
#print axioms MultiPathForests.Presentation.gap_single_path
#print axioms MultiPathForests.Presentation.graph_lt
