import OMAStatements.S_opg_erdos_posa_property_for_long_directed_cycles
import RootedPacking

/-!
# A guarded-subtree criterion for long directed cycles

Use the exact registered injective cyclic sequences. They form a finite
family because an injective sequence has at most as many terms as the graph
has vertices. A guarded rooted-subtree representation gives a quantitative
packing-or-hitting theorem for this family.

Source: https://arxiv.org/abs/1411.5681 (long directed cycles).
Related bounded-width argument: https://arxiv.org/abs/1603.02504, Lemma 4.2.
Credit: AI agents by Baris Ari.
-/

namespace DirectedCyclePacking

open OMA.S_opg_erdos_posa_property_for_long_directed_cycles

/-- Registered long cycles with the redundant finite bound on their length made explicit. -/
abbrev LongCycle {V : Type} [Fintype V] (D : Digraph V) (ℓ : ℕ) :=
  {c : Σ m : Fin (Fintype.card V + 1), Fin m.val → V //
    ℓ ≤ c.1.val ∧ IsDirectedCycle D c.2}

/-- The finite representation can hold every qualifying registered cycle. -/
private def indexedCycle {V : Type} [Fintype V] {D : Digraph V} {ℓ m : ℕ}
    (c : Fin m → V) (hlen : ℓ ≤ m) (hc : IsDirectedCycle D c) : LongCycle D ℓ :=
  ⟨⟨⟨m, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective c hc.1)⟩, c⟩, hlen, hc⟩

/-- With guards of size at most `w`, the registered alternatives hold with bound `(n-1)*w`. -/
theorem long_cycle_packing_or_hitting {V α : Type} [Fintype V] [PartialOrder α]
    (D : Digraph V) (ℓ n w : ℕ) (support : LongCycle D ℓ → Set α)
    (top : LongCycle D ℓ → α) (depth : α → ℕ) (hdepth : StrictMono depth)
    (hchain : ∀ {x y z : α}, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x)
    (htop : ∀ i, top i ∈ support i) (hmin : ∀ i {x}, x ∈ support i → top i ≤ x)
    (hinterval : ∀ i {x y}, top i ≤ x → x ≤ y → y ∈ support i → x ∈ support i)
    (home : V → α) (guard : α → Finset V)
    (hhome : ∀ i {v}, v ∈ Set.range i.val.2 → home v ∈ support i)
    (hguard : ∀ i {a}, a ∈ support i → ∃ v ∈ guard a, v ∈ Set.range i.val.2)
    (hwidth : ∀ a, (guard a).card ≤ w) :
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ (n - 1) * w ∧
        ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m → IsDirectedCycle D c → ∃ i, c i ∈ T) := by
  classical
  let : Fintype (LongCycle D ℓ) := Fintype.ofFinite _
  rcases guarded_packing_or_hitting support top depth hdepth hchain htop hmin hinterval
      (fun i => Set.range i.val.2) home guard w n hhome hguard hwidth Finset.univ with
    ⟨p, _, hcard, hpack⟩ | ⟨T, hcard, hhit⟩
  · obtain ⟨cycle, hs⟩ : ∃ f : Fin n ↪ LongCycle D ℓ, Set.range f ⊆ p :=
      Function.Embedding.exists_of_card_le_finset (by simpa using hcard)
    exact Or.inl ⟨fun j => (cycle j).val.1.val, fun j => (cycle j).val.2,
      fun j => (cycle j).property, fun i j hij =>
        hpack _ (hs ⟨i, rfl⟩) _ (hs ⟨j, rfl⟩) (cycle.injective.ne hij)⟩
  · refine Or.inr ⟨T, hcard, fun m c hlen hc => ?_⟩
    obtain ⟨_, hv, j, rfl⟩ := hhit (indexedCycle c hlen hc) (Finset.mem_univ _)
    exact ⟨j, hv⟩

end DirectedCyclePacking
