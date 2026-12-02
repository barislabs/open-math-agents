import Mathlib

/-! An exact small real arrangement whose compatible additive labels collapse. -/

namespace H2SparseLabelCollapse

theorem endpoints_agree {G : Type*} [AddCommGroup G]
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : G)
    (first : a₁ + b₁ = a₃ + b₀)
    (second : a₂ + b₃ = a₃ + b₂)
    (third : a₀ + b₃ = a₁ + b₂)
    (fourth : a₀ + b₂ = a₂ + b₁)
    (fifth : a₁ + b₃ = a₂ + b₂)
    (sixth : a₀ + b₁ = a₁ + b₀) :
    (a₀ = a₁ ∧ a₁ = a₂ ∧ a₂ = a₃) ∧ (b₀ = b₁ ∧ b₁ = b₂ ∧ b₂ = b₃) := by
  have balance {a b c d : G} (same : a + b = c + d) : c - a = b - d := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm c d, add_comm b a]
    simpa [add_comm] using same.symm
  have row₂ : a₃ - a₂ = b₃ - b₂ := balance second
  have row₀ : a₁ - a₀ = b₃ - b₂ := balance third
  have row₁ : a₂ - a₁ = b₃ - b₂ := balance fifth
  have col₀ : b₁ - b₀ = b₃ - b₂ := (balance sixth).symm.trans row₀
  have twice : (b₃ - b₂) + (b₃ - b₂) = b₃ - b₂ := by
    calc
      _ = (a₂ - a₁) + (a₃ - a₂) := by rw [row₁, row₂]
      _ = a₃ - a₁ := by abel
      _ = b₁ - b₀ := balance first
      _ = b₃ - b₂ := col₀
  have zero : b₃ - b₂ = 0 := add_left_cancel (by simpa only [add_zero] using twice)
  have a01 := sub_eq_zero.mp (row₀.trans zero)
  have a12 := sub_eq_zero.mp (row₁.trans zero)
  have a23 := sub_eq_zero.mp (row₂.trans zero)
  have b12 : b₂ = b₁ := sub_eq_zero.mp (by rw [← balance fourth, a12, a01, sub_self])
  exact ⟨⟨a01.symm, a12.symm, a23.symm⟩,
    ⟨(sub_eq_zero.mp (col₀.trans zero)).symm, b12.symm, (sub_eq_zero.mp zero).symm⟩⟩

abbrev Triple := ℤ × ℤ × ℤ
abbrev Secant := ℕ × ℕ

def cross (a b : Triple) : Triple :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2,
    a.1 * b.2.1 - a.2.1 * b.1)

def dot (a b : Triple) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def anchors : List Triple :=
  [(4, 1059, 1), (-2, 1339, 1), (-5, 1608, 1), (7, 1962, 1),
    (1000, 946, 1), (1006, 1274, 1), (1010, 1532, 1), (1000, 1881, 1)]

def pairs : List (Secant × Secant) :=
  [((1, 5), (3, 4)), ((2, 7), (3, 6)), ((0, 7), (1, 6)),
    ((0, 6), (2, 5)), ((1, 7), (2, 6)), ((0, 5), (1, 4))]

def auxiliary : List Secant :=
  [(2, 4), (0, 2), (5, 6), (4, 5), (4, 6), (0, 3),
    (1, 2), (4, 7), (3, 5), (3, 7), (1, 3), (2, 3)]

def join (s : Secant) : Triple := cross anchors[s.1]! anchors[s.2]!

def carriers : List Secant := pairs.flatMap fun p => [p.1, p.2]

def middle : List Triple := pairs.map fun p => cross (join p.1) (join p.2)

def last : List Triple :=
  (carriers.zip auxiliary).map fun p => cross (join p.1) (join p.2)

def drawing : List Triple := anchors ++ middle ++ last

def lineCount (line : Triple) : ℕ :=
  (drawing.filter fun p => dot line p == 0).length

def certificate : Bool :=
  drawing.length == 26 &&
  drawing.all (fun p => p.2.2 != 0) &&
  carriers.length == 12 &&
  decide (List.Nodup (carriers ++ auxiliary)) &&
  !(carriers ++ auxiliary).contains (0, 4) &&
  ((List.range anchors.length).all fun i => (List.range i).all fun j =>
    (List.range j).all fun k => dot (cross anchors[i]! anchors[j]!) anchors[k]! != 0) &&
  (carriers.zipIdx.all fun (s, i) =>
    let line := join s
    lineCount line == 4 && dot line middle[i / 2]! == 0 && dot line last[i]! == 0) &&
  (List.range drawing.length).all fun i =>
    (List.range i).all fun j =>
      let line := cross drawing[i]! drawing[j]!
      line != (0, 0, 0) &&
        (lineCount line ≤ 3 ||
          ((lineCount line == 4) && carriers.any (fun s => cross line (join s) == (0, 0, 0))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem arrangement_checked : certificate = true := by decide

theorem distinct_witness_endpoints :
    (pairs ++ carriers.zip auxiliary).all
      (fun (s, t) => s.1 < s.2 && s.2 < 8 && t.1 < t.2 && t.2 < 8 &&
        s.1 != t.1 && s.1 != t.2 && s.2 != t.1 && s.2 != t.2) = true := by decide

theorem anchor_budget : anchors.length ^ 2 ≤ 3 * drawing.length := by decide

#print axioms endpoints_agree
#print axioms arrangement_checked
#print axioms distinct_witness_endpoints
#print axioms anchor_budget

end H2SparseLabelCollapse
