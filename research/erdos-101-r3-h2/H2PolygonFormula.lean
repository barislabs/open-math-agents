import PrimePolygonH2

namespace H2PolygonFormula

open H2Chords H2CircleGeometry
open EuclideanGeometry
open scoped ComplexConjugate

abbrev V := Fin 3 → ℂ

def cross (u v : V) : V :=
  ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]

def dot (u v : V) : ℂ := u 0*v 0+u 1*v 1+u 2*v 2

def anchor (a : ℂ) : V := ![a^2,1,a]
def chord (a b : ℂ) : V := ![1,a*b,-(a+b)]
def intersection (a b c d : ℂ) : V :=
  ![xNumerator a b c d,yNumerator a b c d,denominator a b c d]

theorem anchor_on_chord (a b : ℂ) :
    dot (chord a b) (anchor a)=0 ∧ dot (chord a b) (anchor b)=0 := by
  constructor <;> simp [dot,chord,anchor] <;> ring

theorem intersection_cross (a b c d : ℂ) :
    cross (chord a b) (chord c d)=intersection a b c d := by
  ext i
  fin_cases i <;> simp [cross,chord,intersection,xNumerator,yNumerator,denominator] <;> ring

theorem intersection_incident (a b c d : ℂ) :
    dot (chord a b) (intersection a b c d)=0 ∧
    dot (chord c d) (intersection a b c d)=0 := by
  constructor <;> simp [dot,chord,intersection,xNumerator,yNumerator,denominator] <;> ring

/-- Distinct unordered endpoint pairs give distinct nonzero chord forms. -/
theorem intersection_nonzero (a b c d : ℂ)
    (different : ({a,b}:Set ℂ)≠{c,d}) : intersection a b c d≠0 := by
  intro zero
  have hy := congrFun zero 1
  have hz := congrFun zero 2
  change c+d-a-b=0 at hy
  change c*d-a*b=0 at hz
  have factor : (a-c)*(a-d)=0 := by linear_combination -a*hy+hz
  rcases mul_eq_zero.mp factor with ac | ad
  · have ac := sub_eq_zero.mp ac
    have bd : b=d := by linear_combination -hy-ac
    apply different
    simp [ac,bd]
  · have ad := sub_eq_zero.mp ad
    have bc : b=c := by linear_combination -hy-ad
    apply different
    simp [ad,bc,Set.pair_comm]

theorem coord_injective : Function.Injective coord := by
  intro p q eq
  have real := congrArg Complex.re eq
  have imag := congrArg Complex.im eq
  ext i
  fin_cases i
  · simpa [coord] using real
  · simpa [coord] using imag

theorem distinct_chords (a b c d : ℝ²) (different : line[ℝ,a,b]≠line[ℝ,c,d]) :
    ({coord a,coord b}:Set ℂ)≠{coord c,coord d} := by
  intro eq
  have injective := Set.image_injective.mpr coord_injective
  have original : ({a,b}:Set ℝ²)={c,d} := injective (by simpa only [Set.image_pair] using eq)
  exact different (congrArg (affineSpan ℝ) original)

/-- A genuine finite intersection of distinct unit-circle chords has a
nonzero denominator, without primality or any separation assumption. -/
theorem denominator_nonzero (p a b c d : ℝ²)
    (ha : coord a*conj (coord a)=1) (hb : coord b*conj (coord b)=1)
    (hc : coord c*conj (coord c)=1) (hd : coord d*conj (coord d)=1)
    (left : p∈line[ℝ,a,b]) (right : p∈line[ℝ,c,d])
    (different : line[ℝ,a,b]≠line[ℝ,c,d]) :
    denominator (coord a) (coord b) (coord c) (coord d)≠0 := by
  intro zero
  obtain ⟨hx,hy⟩ := numerators p a b c d ha hb hc hd left right
  apply intersection_nonzero (coord a) (coord b) (coord c) (coord d)
    (distinct_chords a b c d different)
  ext i
  fin_cases i <;> simp [intersection,hx,hy,zero]

theorem actual_formula (p a b c d : ℝ²)
    (ha : coord a*conj (coord a)=1) (hb : coord b*conj (coord b)=1)
    (hc : coord c*conj (coord c)=1) (hd : coord d*conj (coord d)=1)
    (left : p∈line[ℝ,a,b]) (right : p∈line[ℝ,c,d])
    (different : line[ℝ,a,b]≠line[ℝ,c,d]) :
    coord p=xNumerator (coord a) (coord b) (coord c) (coord d) /
      denominator (coord a) (coord b) (coord c) (coord d) := by
  have nonzero := denominator_nonzero p a b c d ha hb hc hd left right different
  have hx := (numerators p a b c d ha hb hc hd left right).1
  apply (eq_div_iff nonzero).mpr
  simpa [mul_comm] using hx.symm

theorem actual_projective (p a b c d : ℝ²)
    (ha : coord a*conj (coord a)=1) (hb : coord b*conj (coord b)=1)
    (hc : coord c*conj (coord c)=1) (hd : coord d*conj (coord d)=1)
    (left : p∈line[ℝ,a,b]) (right : p∈line[ℝ,c,d])
    (different : line[ℝ,a,b]≠line[ℝ,c,d]) :
    denominator (coord a) (coord b) (coord c) (coord d)≠0 ∧
    intersection (coord a) (coord b) (coord c) (coord d)=
      denominator (coord a) (coord b) (coord c) (coord d) • ![coord p,conj (coord p),1] := by
  refine ⟨denominator_nonzero p a b c d ha hb hc hd left right different,?_⟩
  obtain ⟨hx,hy⟩ := numerators p a b c d ha hb hc hd left right
  ext i
  fin_cases i <;> simp [intersection,hx,hy,smul_eq_mul]

end H2PolygonFormula

#print axioms H2PolygonFormula.intersection_cross
#print axioms H2PolygonFormula.intersection_incident
#print axioms H2PolygonFormula.intersection_nonzero
#print axioms H2PolygonFormula.denominator_nonzero
#print axioms H2PolygonFormula.actual_formula
#print axioms H2PolygonFormula.actual_projective
