import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cycles in unions of internally vertex-disjoint paths

At an internal vertex of a path, a cycle using one of its incident edges must use
the other. This forces the whole path. At a common endpoint the cycle must then use
another path, and conversely any two whole paths form a cycle.

Credit: @barislabs
AI agents by Baris Ari
-/

namespace MultiPathForests

open SimpleGraph Set
open scoped Sym2

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- The set of edges traversed by a walk. -/
def walkEdges {u v : V} (p : G.Walk u v) : Set (Sym2 V) := {e | e ∈ p.edges}

/-- An edge incident to the start of a path is its first edge. -/
private lemma path_head_edge {a b c : V} {h : G.Adj a b} {p : G.Walk b c}
    (hp : (Walk.cons h p).IsPath) {e : Sym2 V} (he : e ∈ (Walk.cons h p).edges)
    (ha : a ∈ e) : e = s(a, b) := by
  rcases List.mem_cons.mp he with he | he
  · exact he
  · exact ((Walk.cons_isPath_iff _ _).mp hp |>.2 (Walk.mem_support_of_mem_edges he ha)).elim

/-- A cycle has two distinct incident edges at its starting vertex. -/
private lemma cycle_two_at_start {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    ∃ e ∈ p.edges, ∃ f ∈ p.edges, a ∈ e ∧ a ∈ f ∧ e ≠ f := by
  cases p with
  | nil => exact (hp.ne_nil rfl).elim
  | cons h q =>
    obtain ⟨f, hf, haf⟩ :=
      (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Walk.not_nil_of_ne h.ne.symm)).mp
        q.end_mem_support
    refine ⟨_, List.mem_cons_self, f, List.mem_cons_of_mem _ hf,
      Sym2.mem_mk_left _ _, haf, ?_⟩
    exact fun hEq => (List.nodup_cons.mp hp.isTrail.edges_nodup).1 (hEq ▸ hf)

/-- An edge of a cycle has an alternative incident cycle edge at each of its endpoints. -/
private lemma cycle_alternative [DecidableEq V] {a x : V} {p : G.Walk a a} (hp : p.IsCycle)
    {e : Sym2 V} (he : e ∈ p.edges) (hx : x ∈ e) :
    ∃ f ∈ p.edges, x ∈ f ∧ f ≠ e := by
  have hs := Walk.mem_support_of_mem_edges he hx
  obtain ⟨g, hg, f, hf, hxg, hxf, hne⟩ :=
    cycle_two_at_start (p.rotate x hs) (hp.rotate hs)
  have hperm := (p.rotate_edges x hs).perm
  by_cases h : g = e
  · exact ⟨f, hperm.mem_iff.mp hf, hxf, h ▸ hne.symm⟩
  · exact ⟨g, hperm.mem_iff.mp hg, hxg, h⟩

/-- A selection closed under continuation at internal vertices contains all or none of a path. -/
private lemma path_propagate {a b : V} (p : G.Walk a b) (hp : p.IsPath) (D : Set (Sym2 V))
    (closed : ∀ x ∈ p.support, x ≠ a → x ≠ b → ∀ e ∈ p.edges, x ∈ e → e ∈ D →
      ∃ f ∈ p.edges, x ∈ f ∧ f ≠ e ∧ f ∈ D)
    (hit : ∃ e ∈ p.edges, e ∈ D) : walkEdges p ⊆ D := by
  induction p with
  | nil => simp [walkEdges]
  | @cons a x b h q ih =>
    have ⟨hq, ha⟩ := (Walk.cons_isPath_iff _ _).mp hp
    cases q with
    | nil =>
      obtain ⟨e, he, hD⟩ := hit
      have he' : e = s(a, x) := by simpa using he
      simpa [walkEdges, he'] using hD
    | @cons _ y _ h' r =>
      have hxb : x ≠ b := fun hxb => ((Walk.cons_isPath_iff _ _).mp hq).2
        (hxb ▸ r.end_mem_support)
      have hx : x ∈ (Walk.cons h (Walk.cons h' r)).support :=
        List.mem_cons_of_mem _ (Walk.cons h' r).start_mem_support
      have closed' : ∀ z ∈ (Walk.cons h' r).support, z ≠ x → z ≠ b →
          ∀ e ∈ (Walk.cons h' r).edges, z ∈ e → e ∈ D →
            ∃ f ∈ (Walk.cons h' r).edges, z ∈ f ∧ f ≠ e ∧ f ∈ D := by
        intro z hz hzx hzb e he hze hD
        have hza : z ≠ a := fun hh => ha (hh ▸ hz)
        obtain ⟨f, hf, hzf, hne, hfD⟩ :=
          closed z (List.mem_cons_of_mem _ hz) hza hzb e (List.mem_cons_of_mem _ he) hze hD
        rcases List.mem_cons.mp hf with rfl | hf
        · change z ∈ s(a, x) at hzf
          exact ((Sym2.mem_iff.mp hzf).elim hza hzx).elim
        · exact ⟨f, hf, hzf, hne, hfD⟩
      have forward (hD : s(a, x) ∈ D) : s(x, y) ∈ D := by
        obtain ⟨f, hf, hxf, hne, hfD⟩ :=
          closed x hx h.ne.symm hxb _ List.mem_cons_self (Sym2.mem_mk_right _ _) hD
        have hft := (List.mem_cons.mp hf).resolve_left hne
        exact path_head_edge hq hft hxf ▸ hfD
      have back (hD : s(x, y) ∈ D) : s(a, x) ∈ D := by
        obtain ⟨f, hf, hxf, hne, hfD⟩ :=
          closed x hx h.ne.symm hxb _ (List.mem_cons_of_mem _ List.mem_cons_self)
            (Sym2.mem_mk_left _ _) hD
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hfD
        · exact (hne (path_head_edge hq hf hxf)).elim
      obtain ⟨e, he, hD⟩ := hit
      have tailHit : ∃ f ∈ (Walk.cons h' r).edges, f ∈ D := by
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨_, List.mem_cons_self, forward hD⟩
        · exact ⟨_, he, hD⟩
      have tailAll := ih hq closed' tailHit
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact back (tailAll List.mem_cons_self)
      · exact tailAll hf

/-- A graph is the union of distinct internally vertex-disjoint paths with common endpoints. -/
structure Presentation (I : Type*) (G : SimpleGraph V) (u v : V) where
  ends_ne : u ≠ v
  path : I → G.Walk u v
  isPath : ∀ i, (path i).IsPath
  distinct : Function.Injective path
  internallyDisjoint : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ (path i).support,
    x ∈ (path j).support → x = u ∨ x = v
  cover : ∀ ⦃e⦄, e ∈ G.edgeSet → ∃ i, e ∈ (path i).edges

namespace Presentation

variable {I : Type*} (P : Presentation I G u v)

/-- The edge set of one path. -/
def edges (i : I) : Set (Sym2 V) := walkEdges (P.path i)

/-- The path edge sets are disjoint. -/
lemma disjoint_edges {i j : I} (hij : i ≠ j) : Disjoint (P.edges i) (P.edges j) := by
  apply Set.disjoint_left.mpr
  intro e hi hj
  induction e using Sym2.ind with
  | h a b =>
    have ha := P.internallyDisjoint hij a
      ((P.path i).fst_mem_support_of_mem_edges hi) ((P.path j).fst_mem_support_of_mem_edges hj)
    have hb := P.internallyDisjoint hij b
      ((P.path i).snd_mem_support_of_mem_edges hi) ((P.path j).snd_mem_support_of_mem_edges hj)
    have hab := ((P.path i).adj_of_mem_edges hi).ne
    have he : s(a, b) = s(u, v) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab rfl).elim
    have pi := (P.isPath i).eq_adj_toWalk_of_mem_edges (he ▸ hi)
    have pj := (P.isPath j).eq_adj_toWalk_of_mem_edges (he ▸ hj)
    exact hij (P.distinct (pi.trans pj.symm))

/-- Every path has an edge, including an edge incident to the first common endpoint. -/
lemma first_edge (i : I) :
    ∃ e ∈ P.edges i, u ∈ e ∧ ∀ f ∈ P.edges i, u ∈ f → f = e := by
  have hp := P.isPath i
  have hn : ¬ (P.path i).Nil := Walk.not_nil_of_ne P.ends_ne
  change ∃ e ∈ walkEdges (P.path i), u ∈ e ∧ ∀ f ∈ walkEdges (P.path i), u ∈ f → f = e
  generalize P.path i = p at hp hn ⊢
  cases p with
  | nil => exact (hn (by simp)).elim
  | cons h q =>
    exact ⟨_, List.mem_cons_self, Sym2.mem_mk_left _ _, fun _ => path_head_edge hp⟩

/-- Two of the paths form a cycle using exactly their union of edges. -/
lemma pair_cycle {i j : I} (hij : i ≠ j) :
    ∃ p : G.Walk u u, p.IsCycle ∧ walkEdges p = P.edges i ∪ P.edges j := by
  let p := P.path i
  let q := (P.path j).reverse
  have hp := P.isPath i
  have hq := (Walk.isPath_reverse_iff _).mpr (P.isPath j)
  have hd : p.support.tail.Disjoint q.support.tail := by
    intro x hx hy
    have hpx : x ∈ p.support := List.mem_of_mem_tail hx
    have hqx : x ∈ (P.path j).support := by
      simpa [q] using (List.mem_of_mem_tail hy : x ∈ q.support)
    rcases P.internallyDisjoint hij x hpx hqx with rfl | rfl
    · exact (List.nodup_cons.mp (p.cons_tail_support ▸ hp.support_nodup)).1 hx
    · exact (List.nodup_cons.mp (q.cons_tail_support ▸ hq.support_nodup)).1 hy
  have hn : 1 < p.length ∨ 1 < q.length := by
    by_contra! hh
    exact hij (P.distinct (Walk.eq_of_length_le_one hh.1 (by simpa [q] using hh.2)))
  refine ⟨p.append q, hp.isCycle_append hq hd hn, ?_⟩
  ext e
  simp [walkEdges, edges, p, q, Walk.edges_append]

/-- Every cycle contains two of the paths in full. -/
lemma cycle_contains_pair {x : V} {c : G.Walk x x} (hc : c.IsCycle) :
    ∃ i j, i ≠ j ∧ P.edges i ⊆ walkEdges c ∧ P.edges j ⊆ walkEdges c := by
  classical
  have whole (i : I) (hit : ∃ e ∈ P.edges i, e ∈ walkEdges c) :
      P.edges i ⊆ walkEdges c := by
    apply path_propagate (P.path i) (P.isPath i) _ _ hit
    intro z hz hzu hzv e _ hze hec
    obtain ⟨f, hfc, hzf, hne⟩ := cycle_alternative hc hec hze
    obtain ⟨j, hj⟩ := P.cover (c.edges_subset_edgeSet hfc)
    have hij : i = j := by
      by_contra h
      exact (P.internallyDisjoint h z hz (Walk.mem_support_of_mem_edges hj hzf)).elim hzu hzv
    exact ⟨f, hij.symm ▸ hj, hzf, hne, hfc⟩
  have hx := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp c.start_mem_support
  obtain ⟨e, he, _⟩ := hx
  obtain ⟨i, hi⟩ := P.cover (c.edges_subset_edgeSet he)
  have hiall := whole i ⟨e, hi, he⟩
  obtain ⟨g, hg, hug, hfirst⟩ := P.first_edge i
  obtain ⟨f, hf, huf, hne⟩ := cycle_alternative hc (hiall hg) hug
  obtain ⟨j, hj⟩ := P.cover (c.edges_subset_edgeSet hf)
  exact ⟨i, j, fun h => hne (hfirst f (h.symm ▸ hj) huf), hiall, whole j ⟨f, hj, hf⟩⟩

/-- An edge subset is acyclic exactly when it contains at most one whole path. -/
theorem acyclic_iff {F : Set (Sym2 V)} (hF : F ⊆ G.edgeSet) :
    (fromEdgeSet F).IsAcyclic ↔
      ∀ ⦃i j⦄, i ≠ j → P.edges i ⊆ F → ¬ P.edges j ⊆ F := by
  constructor
  · intro hf i j hij hi hj
    obtain ⟨p, hp, h⟩ := P.pair_cycle hij
    have transfer (e) (he : e ∈ p.edges) : e ∈ (fromEdgeSet F).edgeSet := by
      rw [edgeSet_fromEdgeSet]
      exact ⟨Set.union_subset hi hj (h ▸ (show e ∈ walkEdges p from he)),
        G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
    exact hf (p.transfer _ transfer) (hp.transfer transfer)
  · intro h x c hc
    have sub (e) (he : e ∈ c.edges) : e ∈ F := by
      have hm := c.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet] at hm
      exact hm.1
    let q := c.transfer G (fun e he => hF (sub e he))
    have hq : q.IsCycle := hc.transfer _
    obtain ⟨i, j, hij, hi, hj⟩ := P.cycle_contains_pair hq
    have hsub : walkEdges q ⊆ F := by
      intro e he
      exact sub e (c.edges_transfer _ ▸ he)
    exact h hij (hi.trans hsub) (hj.trans hsub)

end Presentation
end MultiPathForests

#print axioms MultiPathForests.Presentation.acyclic_iff

