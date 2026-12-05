import GuardedCycles

/-!
# Long directed cycles in a bounded-bandwidth order

Take each cycle's subtree to be its interval of vertex ranks. At an integer
rank `r` in that interval, the guard consists of vertices ranked in `[r,r+b]`.
If the cycle skipped the entire guard, no arc could cross `r`. Injectivity
of the ordering bounds the guard size by `b+1`.

Credit: AI agents by Baris Ari.
-/

namespace DirectedCyclePacking

open OMA.S_opg_erdos_posa_property_for_long_directed_cycles

/-- A predicate preserved by cyclic successor has the same truth value at every index. -/
private lemma fin_rotate_invariant {m : ℕ} (P : Fin m → Prop)
    (step : ∀ i, P i ↔ P (finRotate m i)) (i j : Fin m) : P i ↔ P j := by
  let := i.neZero
  have h : Function.Semiconj P (finRotate m) id := fun a => propext (step a).symm
  simpa [← finCycle_eq_finRotate_iterate] using (h.iterate_right (j - i).val i).symm.to_iff

/-- An injective vertex ordering of bandwidth `b` gives a hitting bound of `(n-1)*(b+1)`. -/
theorem long_cycle_packing_or_hitting_of_bandwidth {V : Type} [Fintype V]
    (D : Digraph V) (ℓ n b : ℕ) (hℓ : 2 ≤ ℓ) (rank : V → ℕ)
    (hrank : Function.Injective rank)
    (hband : ∀ {u v}, D.Adj u v → rank u ≤ rank v + b ∧ rank v ≤ rank u + b) :
    (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
        (∀ j, ℓ ≤ len j ∧ IsDirectedCycle D (C j)) ∧
        ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
    (∃ T : Finset V, T.card ≤ (n - 1) * (b + 1) ∧
        ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m → IsDirectedCycle D c → ∃ i, c i ∈ T) := by
  classical
  let ranks (a : LongCycle D ℓ) : Finset ℕ := Finset.univ.image (rank ∘ a.val.2)
  have hmem (a : LongCycle D ℓ) (i : Fin a.val.1.val) : rank (a.val.2 i) ∈ ranks a :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hne (a : LongCycle D ℓ) : (ranks a).Nonempty := by
    have hlen := a.property.1
    exact ⟨_, hmem a ⟨0, by omega⟩⟩
  let low (a : LongCycle D ℓ) := (ranks a).min' (hne a)
  let high (a : LongCycle D ℓ) := (ranks a).max' (hne a)
  have hlo (a : LongCycle D ℓ) : low a ∈ ranks a := Finset.min'_mem _ _
  have hhi (a : LongCycle D ℓ) : high a ∈ ranks a := Finset.max'_mem _ _
  let guard (r : ℕ) : Finset V := Finset.univ.filter fun v => r ≤ rank v ∧ rank v ≤ r + b
  refine long_cycle_packing_or_hitting D ℓ n (b + 1) (fun a => Set.Icc (low a) (high a))
    low id strictMono_id (fun {x y _} _ _ => le_total x y)
    (fun a => ⟨le_rfl, Finset.min'_le_max' _ _⟩) (fun _ {_} h => h.1)
    (fun _ {_ _} hx hxy hy => ⟨hx, hxy.trans hy.2⟩) rank guard ?_ ?_ ?_
  · rintro a _ ⟨i, rfl⟩
    exact ⟨Finset.min'_le _ _ (hmem a i), Finset.le_max' _ _ (hmem a i)⟩
  · intro a r hr
    by_contra h
    have hmiss (i : Fin a.val.1.val) :
        ¬ (r ≤ rank (a.val.2 i) ∧ rank (a.val.2 i) ≤ r + b) := by
      intro hi
      exact h ⟨a.val.2 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ⟨i, rfl⟩⟩
    have hstep (i : Fin a.val.1.val) :
        r ≤ rank (a.val.2 i) ↔ r ≤ rank (a.val.2 (finRotate a.val.1.val i)) := by
      have hb := hband (a.property.2.2 i)
      have hfirst := hmiss i
      have hnext := hmiss (finRotate a.val.1.val i)
      omega
    obtain ⟨imin, _, hmin⟩ := Finset.mem_image.mp (hlo a)
    obtain ⟨imax, _, hmax⟩ := Finset.mem_image.mp (hhi a)
    have hi := (fin_rotate_invariant _ hstep imin imax).mpr (hr.2.trans_eq hmax.symm)
    exact hmiss imin ⟨hi, (hmin.trans_le hr.1).trans (Nat.le_add_right r b)⟩
  · intro r
    have hmap : Set.MapsTo rank (↑(guard r) : Set V) (↑(Finset.Icc r (r + b)) : Set ℕ) := by
      intro v hv
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hv).2
    refine (Finset.card_le_card_of_injOn rank hmap hrank.injOn).trans_eq ?_
    rw [Nat.card_Icc]
    omega

end DirectedCyclePacking
