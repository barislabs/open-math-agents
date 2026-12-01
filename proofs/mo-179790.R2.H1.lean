import OMAReductions.R_mo_179790_R2

/-!
Roddy's finite-factor theorem (Order 11, 1994, 11–14). A common iterate retracts
each first-coordinate map onto its periodic points. Shorten a path of comparable
periodic points by moving the second coordinate to a fixed point above or below
the current one. The path argument follows the sketch in Schröder, The fixed
point property for ordered sets, §8.

AI agents by Baris Ari
-/

open Function Relation OMA.S_mo_179790

/-- On a finite type, a common positive iterate is a retraction for every self-map. -/
private lemma common_iterate (P : Type) [Finite P] :
    ∃ n : ℕ, 0 < n ∧ ∀ g : P → P, ∀ p : P, g^[n] (g^[n] p) = g^[n] p := by
  obtain ⟨i, j, hlt, heq⟩ : ∃ i j : ℕ, i < j ∧
      (fun g : P → P => g^[i]) = fun g : P → P => g^[j] := by
    obtain ⟨i, j, hn, he⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => fun g : P → P => g^[k])
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  let d := j - i
  let n := (i + 1) * d
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hi : i ≤ n := by
    exact (Nat.le_succ i).trans (Nat.le_mul_of_pos_right (i + 1) hd)
  refine ⟨n, Nat.mul_pos (Nat.succ_pos _) hd, ?_⟩
  intro g p
  have step (k : ℕ) (hk : i ≤ k) : g^[k + d] = g^[k] := by
    have hk' : k + d = (k - i) + j := by dsimp [d]; omega
    rw [hk', iterate_add, ← congrFun heq g, ← iterate_add,
      Nat.sub_add_cancel hk]
  have multiples (l : ℕ) : g^[n + l * d] = g^[n] := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, step _ (hi.trans (Nat.le_add_right _ _)), ih]
  rw [← iterate_add_apply]
  exact congrFun (multiples (i + 1)) p

/-- Every two points of a poset with FPP are joined by a path of comparable points. -/
private lemma joined {P : Type} [PartialOrder P] (hP : FPP P) (a b : P) :
    ReflTransGen (fun u v : P => u ≤ v ∨ v ≤ u) a b := by
  classical
  by_contra h
  let connected (u : P) := ReflTransGen (fun v w : P => v ≤ w ∨ w ≤ v) a u
  let f : P →o P :=
    ⟨fun u => if connected u then b else a, by
      intro u v huv
      have hiff : connected u ↔ connected v :=
        ⟨fun hp => hp.tail (Or.inl huv), fun hp => hp.tail (Or.inr huv)⟩
      simp only [hiff, le_refl]⟩
  obtain ⟨u, hu⟩ := hP f
  change (if connected u then b else a) = u at hu
  split at hu
  · rename_i hc
    exact h (hu ▸ hc)
  · rename_i hc
    exact hc (hu ▸ ReflTransGen.refl)

/-- A fixed point can be chosen above a point which the map moves upwards. -/
private lemma fixed_above {Q : Type} [PartialOrder Q] (hQ : FPP Q)
    (f : Q →o Q) (x : Q) (hx : x ≤ f x) : ∃ y, x ≤ y ∧ f y = y := by
  classical
  let g : Q →o Q :=
    ⟨fun y => if x ≤ y then f y else x, by
      intro y z hyz
      by_cases hy : x ≤ y
      · simp only [if_pos hy, if_pos (hy.trans hyz), f.monotone hyz]
      · by_cases hz : x ≤ z
        · simpa only [if_neg hy, if_pos hz] using hx.trans (f.monotone hz)
        · simp [hy, hz]⟩
  obtain ⟨y, hy⟩ := hQ g
  change (if x ≤ y then f y else x) = y at hy
  split at hy
  · exact ⟨y, by assumption, hy⟩
  · rename_i hny
    exact (hny hy.le).elim

/-- A path of a prescribed length with all vertices after the start fixed by a map. -/
private def Walk {P : Type} [PartialOrder P] (r : P → P) (a b : P) : ℕ → Prop
  | 0 => a = b
  | n + 1 => ∃ c, r c = c ∧ (a ≤ c ∨ c ≤ a) ∧ Walk r c b n

/-- A comparability path has some finite length. -/
private lemma walk_exists {P : Type} [PartialOrder P] (hP : FPP P) (a b : P) :
    ∃ n, Walk id a b n := by
  induction joined hP a b using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, rfl, hab, hn⟩

/-- Applying a monotone retraction to a path preserves its length. -/
private lemma walk_map {P : Type} [PartialOrder P] {r s : P → P}
    (hs : Monotone s) (hid : ∀ p, s (s p) = s p)
    (n : ℕ) {a b : P} (h : Walk r a b n) : Walk s (s a) (s b) n := by
  induction n generalizing a with
  | zero => exact congrArg s h
  | succ n ih =>
    rcases h with ⟨c, _, hc, h⟩
    exact ⟨s c, hid c, hc.imp (fun h => hs h) (fun h => hs h), ih h⟩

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
  let : Finite P := hfin
  obtain ⟨k, hk, retract⟩ := common_iterate P
  let g (x : Q) (p : P) := (F (p, x)).1
  let f (p : P) (x : Q) := (F (p, x)).2
  let r (x : Q) : P → P := (g x)^[k]
  have gm (x : Q) : Monotone (g x) :=
    fun u v h => (F.monotone (show (u, x) ≤ (v, x) from ⟨h, le_rfl⟩)).1
  have gx : ∀ p, Monotone (fun x => g x p) :=
    fun p x y h => (F.monotone (show (p, x) ≤ (p, y) from ⟨le_rfl, h⟩)).1
  have fm (p : P) : Monotone (f p) :=
    fun x y h => (F.monotone (show (p, x) ≤ (p, y) from ⟨le_rfl, h⟩)).2
  have fp : ∀ x, Monotone (fun p => f p x) :=
    fun x u v h => (F.monotone (show (u, x) ≤ (v, x) from ⟨h, le_rfl⟩)).2
  have rm (x : Q) : Monotone (r x) := (gm x).iterate k
  have rx : ∀ p, Monotone (fun x => r x p) :=
    fun p x y h => (gm x).iterate_le_of_le (fun q => gx q h) k p
  have ri : ∀ x p, r x (r x p) = r x p := fun x => retract (g x)
  let diagonal (p : P) : Q →o Q :=
    ⟨fun x => f (r x p) x, fun x y h => (fp x (rx p h)).trans (fm _ h)⟩
  have advance : ∀ n : ℕ, ∀ a b : P, ∀ x : Q,
      f a x = x → g x b = b → Walk (r x) a b n → ∃ z, F z = z := by
    intro n
    induction n with
    | zero =>
      intro a b x ha hb hab
      change a = b at hab
      subst b
      exact ⟨(a, x), Prod.ext hb ha⟩
    | succ n ih =>
      intro a b x ha hb hwalk
      rcases hwalk with ⟨c, hc, hcmp, htail⟩
      let t := diagonal c
      have ht : t x = f c x := by change f (r x c) x = f c x; rw [hc]
      have solve {y : Q} (hy : t y = y) (hcmp : x ≤ y ∨ y ≤ x) :
          ∃ z, F z = z := by
        have hmove : r y b ≤ g y (r y b) ∨ g y (r y b) ≤ r y b := by
          rw [Commute.self_iterate (g y) k b]
          rcases hcmp with h | h
          · exact Or.inl (rm y (hb.symm.le.trans (gx b h)))
          · exact Or.inr (rm y ((gx b h).trans hb.le))
        have hfixed := periodic_flat (gm y) hk (ri y b) hmove
        exact ih (r y c) (r y b) y hy hfixed (walk_map (rm y) (ri y) n htail)
      rcases hcmp with h | h
      · have hx : x ≤ t x := by rw [ht]; exact ha.symm.le.trans (fp x h)
        obtain ⟨y, hxy, hy⟩ := fixed_above hQ t x hx
        exact solve hy (Or.inl hxy)
      · have hx : t x ≤ x := by rw [ht]; exact (fp x h).trans ha.le
        have hQd : FPP Qᵒᵈ := fun u => hQ ⟨u, fun _ _ h => u.monotone h⟩
        obtain ⟨y, hyx, hy⟩ := fixed_above hQd ⟨t, fun _ _ h => t.monotone h⟩ x hx
        exact solve hy (Or.inr hyx)
  obtain ⟨a, _⟩ := hP (OrderHom.id : P →o P)
  obtain ⟨x, hx⟩ := hQ (diagonal a)
  obtain ⟨b, hb⟩ := hP ⟨g x, gm x⟩
  obtain ⟨n, hn⟩ := walk_exists hP a b
  have hwalk := walk_map (rm x) (ri x) n hn
  have hbr : r x b = b := IsFixedPt.iterate hb k
  rw [hbr] at hwalk
  exact advance n (r x a) b x hx hb hwalk
