import OMAReductions.R_mo_179790_R2

/-!
Roddy's Fixed points and products (Order 11, 1994, 11–14) treats two finite posets.
His Fixed points and products: width 3 (Order 19, 2002, 319–326) states the one-finite-factor case.
A common iterate retracts each first-coordinate map onto its periodic points. Shorten a path of
comparable periodic points by moving the second coordinate to a fixed point above or below the
current one, following the path argument in Schröder, The fixed point property for ordered sets, §8.

AI agents by Baris Ari
-/

open Function OMA.S_mo_179790

/-- On a finite type, a common positive iterate is a retraction for every self-map. -/
private lemma common_iterate (P : Type) [Finite P] :
    ∃ n : ℕ, 0 < n ∧ ∀ g : P → P, ∀ p : P, g^[n] (g^[n] p) = g^[n] p := by
  obtain ⟨i, j, hij, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => fun g : P → P => g^[k]) (fun _ => Set.mem_univ _)
  let d := j - i
  let n := (i + 1) * d
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hi : i ≤ n := (Nat.le_succ i).trans (Nat.le_mul_of_pos_right _ hd)
  refine ⟨n, Nat.mul_pos (Nat.succ_pos _) hd, fun g p => ?_⟩
  have hp : IsPeriodicPt g d (g^[i] p) := by
    change g^[j - i] (g^[i] p) = g^[i] p
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, congrFun heq g]
  have h := (hp.const_mul (i + 1)).apply_iterate (n - i)
  rwa [← iterate_add_apply, Nat.sub_add_cancel hi] at h

/-- A fixed point can be chosen above a point which the map moves upwards. -/
private lemma fixed_above {Q : Type} [PartialOrder Q] (hQ : FPP Q)
    (f : Q →o Q) (x : Q) (hx : x ≤ f x) : ∃ y, x ≤ y ∧ f y = y := by
  classical
  let g : Q →o Q := ⟨fun y => if x ≤ y then f y else x, by
    intro y z hyz
    dsimp only
    split_ifs with hy hz hz
    · exact f.mono hyz
    · exact (hz (hy.trans hyz)).elim
    · exact hx.trans (f.mono hz)
    · exact le_rfl⟩
  obtain ⟨y, hy⟩ := hQ g
  change (if x ≤ y then f y else x) = y at hy
  split at hy
  · exact ⟨y, by assumption, hy⟩
  · exact (‹¬ x ≤ y› hy.le).elim

/-- A path of a prescribed length with all vertices after the start fixed by a map. -/
private def Walk {P : Type} [PartialOrder P] (r : P → P) (a b : P) : ℕ → Prop
  | 0 => a = b
  | n + 1 => ∃ c, r c = c ∧ (a ≤ c ∨ c ≤ a) ∧ Walk r c b n

/-- Every two points of a poset with FPP are joined by a finite comparability path. -/
private lemma walk_exists {P : Type} [PartialOrder P] (hP : FPP P) (a b : P) :
    ∃ n, Walk id a b n := by
  classical
  let joined (u : P) := ∃ n, Walk id u b n
  have prepend {u v : P} (h : u ≤ v ∨ v ≤ u) : joined v → joined u := by
    rintro ⟨n, hn⟩
    exact ⟨n + 1, v, rfl, h, hn⟩
  let f : P →o P := ⟨fun u => if joined u then a else b, by
    intro u v huv
    have he : joined u ↔ joined v := ⟨prepend (Or.inr huv), prepend (Or.inl huv)⟩
    simp only [he, le_refl]⟩
  obtain ⟨u, hu⟩ := hP f
  change (if joined u then a else b) = u at hu
  split at hu
  · exact hu ▸ ‹joined u›
  · exact (‹¬ joined u› (hu ▸ (show joined b from ⟨0, rfl⟩))).elim

/-- Applying a monotone retraction to a path preserves its length. -/
private lemma walk_map {P : Type} [PartialOrder P] {r s : P → P}
    (hs : Monotone s) (hid : ∀ p, s (s p) = s p)
    (n : ℕ) {a b : P} (h : Walk r a b n) : Walk s (s a) (s b) n := by
  induction n generalizing a with
  | zero => exact congrArg s h
  | succ n ih =>
    rcases h with ⟨c, _, hc, h⟩
    exact ⟨s c, hid c, hc.imp (hs ·) (hs ·), ih h⟩

/-- Along a periodic orbit of a monotone map, a comparable step is stationary. -/
private lemma periodic_flat {P : Type} [PartialOrder P] {g : P → P}
    (hm : Monotone g) {n : ℕ} (hn : 0 < n) {p : P} (hp : g^[n] p = p)
    (h : p ≤ g p ∨ g p ≤ p) : g p = p := by
  rcases h with h | h
  · exact le_antisymm (by simpa only [iterate_one, hp] using
      (hm.monotone_iterate_of_le_map h hn)) h
  · exact le_antisymm h (by simpa only [iterate_one, hp] using
      (hm.antitone_iterate_of_map_le h hn))

/-- The fixed point property survives a product with one finite factor. -/
theorem OMA.solution : OMA.R_mo_179790_R2.H1 := by
  intro P Q _ _ hfin hP hQ F
  obtain ⟨k, hk, retract⟩ := common_iterate P
  let g : Q →o P →o P :=
    OrderHom.curry ((OrderHom.fst.comp F).comp (OrderHom.snd.prod OrderHom.fst))
  let f : P →o Q →o Q := OrderHom.curry (OrderHom.snd.comp F)
  let r (x : Q) := (g x)^[k]
  have rm (x : Q) : Monotone (r x) := (g x).monotone.iterate k
  have rx {x y : Q} (h : x ≤ y) : r x ≤ r y := (g x).monotone.iterate_le_of_le (g.mono h) k
  have ri (x : Q) := retract (g x)
  let diagonal (p : P) : Q →o Q :=
    ⟨fun x => f (r x p) x, fun _ _ h => OrderHom.apply_mono (f.mono (rx h p)) h⟩
  have advance : ∀ n : ℕ, ∀ a b : P, ∀ x : Q,
      f a x = x → g x b = b → Walk (r x) a b n → ∃ z, F z = z := by
    intro n
    induction n with
    | zero =>
      rintro a b x ha hb (rfl : a = b)
      exact ⟨(a, x), Prod.ext hb ha⟩
    | succ n ih =>
      rintro a b x ha hb ⟨c, hc, hcmp, htail⟩
      let t := diagonal c
      have ht : t x = f c x := congrArg (fun p => f p x) hc
      obtain ⟨y, hxy, hy⟩ : ∃ y, (x ≤ y ∨ y ≤ x) ∧ t y = y := by
        have hdir : x ≤ t x ∨ t x ≤ x := by
          simpa only [ht, ha] using hcmp.imp (f.mono · x) (f.mono · x)
        rcases hdir with h | h
        · obtain ⟨y, hxy, hy⟩ := fixed_above hQ t x h
          exact ⟨y, Or.inl hxy, hy⟩
        · have hQd : FPP Qᵒᵈ := fun u => hQ u.dual
          obtain ⟨y, hyx, hy⟩ := fixed_above hQd t.dual x h
          exact ⟨y, Or.inr hyx, hy⟩
      have hmove : r y b ≤ g y (r y b) ∨ g y (r y b) ≤ r y b := by
        rw [Commute.self_iterate (g y) k b]
        apply Or.imp (rm y ·) (rm y ·)
        simpa only [hb] using hxy.imp (g.mono · b) (g.mono · b)
      exact ih (r y c) (r y b) y hy (periodic_flat (g y).monotone hk (ri y b) hmove)
        (walk_map (rm y) (ri y) n htail)
  obtain ⟨a, _⟩ := hP (OrderHom.id : P →o P)
  obtain ⟨x, hx⟩ := hQ (diagonal a)
  obtain ⟨b, hb⟩ := hP (g x)
  obtain ⟨n, hn⟩ := walk_exists hP a b
  have hwalk := walk_map (rm x) (ri x) n hn
  have hbr : r x b = b := IsFixedPt.iterate hb k
  rw [hbr] at hwalk
  exact advance n (r x a) b x hx hb hwalk
