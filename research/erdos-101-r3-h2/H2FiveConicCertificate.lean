import Mathlib

/-! Projective specialisation for five labelled points on the parametrised
conic [t^2:1:t]. A zero determinant must be explained by a common secant
for this representative. The certificate computes every point from t. -/

namespace H2FiveConicCertificate

abbrev Point := ℤ × ℤ × ℤ

def cross (p q : Point) : Point :=
  (p.2.1*q.2.2-p.2.2*q.2.1, p.2.2*q.1-p.1*q.2.2, p.1*q.2.1-p.2.1*q.1)

def dot (p q : Point) : ℤ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map (i, ·)

def anchors : List Point := ([1,2,3,5,11] : List ℤ).map fun t => (t^2,1,t)
def edges := pairs 5
def lines := edges.map fun e => cross anchors[e.1]! anchors[e.2]!

def disjointEndpoints (e f : ℕ × ℕ) : Bool :=
  e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

def points : List (Point × ℕ) :=
  (anchors.zipIdx.map fun a =>
    (a.1, ((edges.zipIdx.filter fun e => e.1.1 == a.2 || e.1.2 == a.2).map
      fun e => 2^e.2).sum)) ++
  (((pairs 10).filter fun e => disjointEndpoints edges[e.1]! edges[e.2]!).map fun e =>
    (cross lines[e.1]! lines[e.2]!,2^e.1 + 2^e.2))

def valid : Bool :=
  points.length == 20 && lines.length == 10 &&
  (points.all fun p => p.1 != (0,0,0) && lines.zipIdx.all fun l =>
    (dot p.1 l.1 == 0) == ((p.2 &&& 2^l.2) != 0)) &&
  ((pairs 20).all fun e =>
    let p := points[e.1]!
    let q := points[e.2]!
    let l := cross p.1 q.1
    l != (0,0,0) && (List.range e.1).all fun j =>
      let r := points[j]!
      dot l r.1 != 0 || (p.2 &&& q.2 &&& r.2) != 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem representative_checked : valid = true := by decide

end H2FiveConicCertificate

#print axioms H2FiveConicCertificate.representative_checked
