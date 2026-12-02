import H2PappusBoundary

namespace H2PappusAffine
open EuclideanGeometry H2PatchDeterminants H2PappusBoundary
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem point_ext {p q : HPoint} (hx : p.x=q.x) (hy : p.y=q.y) (hz : p.z=q.z) : p=q := by
  cases p; cases q; cases hx; cases hy; cases hz; rfl

def lift (p : ℝ²) : HPoint := ⟨p 0,p 1,1⟩
def scale (s : ℝ) (p : HPoint) : HPoint := ⟨s*p.x,s*p.y,s*p.z⟩

theorem lift_line (a b c : ℝ²) (on : c∈line[ℝ,a,b]) :
    ∃ t : ℝ,lift c=lin (1-t) t (lift a) (lift b) := by
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp on
  refine ⟨t,?_⟩
  rw [←ht]
  apply point_ext <;> simp [lift,lin,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] <;> ring

theorem meet_scale (a b c d x : ℝ²) (ab : a≠b) (cd : c≠d)
    (on₁ : x∈line[ℝ,a,b]) (on₂ : x∈line[ℝ,c,d])
    (different : line[ℝ,a,b]≠line[ℝ,c,d]) :
    ∃ s : ℝ,s≠0 ∧ meet (lift a) (lift b) (lift c) (lift d)=scale s (lift x) := by
  let u := cross (lift a) (lift b)
  let v := cross (lift c) (lift d)
  have hu := (H2PatchAffineCross.mem_line_iff a b x ab).mp on₁
  have hv := (H2PatchAffineCross.mem_line_iff c d x cd).mp on₂
  simp [H2PatchFrame.triple,H2PatchAffine.liftPoint] at hu hv
  have uz : u.z= -u.x*x 0-u.y*x 1 := by
    dsimp [u,cross,lift]
    nlinarith only [hu]
  have vz : v.z= -v.x*x 0-v.y*x 1 := by
    dsimp [v,cross,lift]
    nlinarith only [hv]
  have eq : cross u v=scale (u.x*v.y-u.y*v.x) (lift x) := by
    apply point_ext <;> dsimp [cross,scale,lift]
    · rw [uz,vz]; ring
    · rw [uz,vz]; ring
    · ring
  refine ⟨u.x*v.y-u.y*v.x,?_,eq⟩
  intro zero
  rw [zero] at eq
  apply different
  apply H2PatchAffineCross.pair_lines_equal a b c d ab cd
  ext i
  fin_cases i
  · have h := congrArg HPoint.x eq
    change _=0
    simpa [u,v,cross,lift,scale,H2PatchFrame.cross,H2PatchAffine.liftPoint,zero] using h
  · have h := congrArg HPoint.y eq
    change _=0
    simpa [u,v,cross,lift,scale,H2PatchFrame.cross,H2PatchAffine.liftPoint,zero] using h
  · have h := congrArg HPoint.z eq
    change _=0
    simpa [u,v,cross,lift,scale,H2PatchFrame.cross,H2PatchAffine.liftPoint] using h

theorem det_scale (u v w : ℝ) (p q r : HPoint) :
    det (scale u p) (scale v q) (scale w r)=u*v*w*det p q r := by
  dsimp [det,scale]
  ring

theorem pappus (A B C a b c X Y Z : ℝ²)
    (ab : A≠b) (aB : a≠B) (ac : A≠c) (aC : a≠C) (bc : B≠c) (bC : b≠C)
    (ABC : C∈line[ℝ,A,B]) (abc : c∈line[ℝ,a,b])
    (X₁ : X∈line[ℝ,A,b]) (X₂ : X∈line[ℝ,a,B])
    (Y₁ : Y∈line[ℝ,A,c]) (Y₂ : Y∈line[ℝ,a,C])
    (Z₁ : Z∈line[ℝ,B,c]) (Z₂ : Z∈line[ℝ,b,C])
    (dx : line[ℝ,A,b]≠line[ℝ,a,B])
    (dy : line[ℝ,A,c]≠line[ℝ,a,C])
    (dz : line[ℝ,B,c]≠line[ℝ,b,C]) (xy : X≠Y) :
    Collinear ℝ ({X,Y,Z}:Set ℝ²) := by
  obtain ⟨t,ht⟩ := lift_line A B C ABC
  obtain ⟨v,hv⟩ := lift_line a b c abc
  have identity := pappus_identity (lift A) (lift B) (lift a) (lift b) (1-t) t (1-v) v
  rw [←ht,←hv] at identity
  obtain ⟨u,un,hu⟩ := meet_scale A b a B X ab aB X₁ X₂ dx
  obtain ⟨v,vn,hv⟩ := meet_scale A c a C Y ac aC Y₁ Y₂ dy
  obtain ⟨w,wn,hw⟩ := meet_scale B c b C Z bc bC Z₁ Z₂ dz
  rw [hu,hv,hw,det_scale] at identity
  have zero : det (lift X) (lift Y) (lift Z)=0 :=
    (mul_eq_zero.mp identity).resolve_left (mul_ne_zero (mul_ne_zero un vn) wn)
  have on : Z∈line[ℝ,X,Y] := (H2PatchAffineCross.mem_line_iff X Y Z xy).mpr zero
  have h := collinear_insert_of_mem_affineSpan_pair on
  convert h using 1
  ext z
  simp [or_comm,or_left_comm]

theorem table_line (P : Fin 17 → ℝ²) (inj : Function.Injective P)
    (on : ∀ i,Collinear ℝ (P '' (block i:Set (Fin 17))))
    (i : Fin 8) (a b c : Fin 17) (ab : a≠b)
    (ha : a∈block i) (hb : b∈block i) (hc : c∈block i) :
    P c∈line[ℝ,P a,P b] :=
  (on i).mem_affineSpan_of_mem_of_ne ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ (inj.ne ab)

theorem different_of_off (P : Fin 17 → ℝ²) (a b c d : Fin 17)
    (off : ¬Collinear ℝ ({P a,P b,P c}:Set ℝ²)) :
    line[ℝ,P a,P b]≠line[ℝ,P c,P d] := by
  intro eq
  have on : P c∈line[ℝ,P a,P b] := by
    rw [eq]
    exact subset_affineSpan ℝ _ (by simp)
  apply off
  have h := collinear_insert_of_mem_affineSpan_pair on
  convert h using 1
  ext z
  simp [or_comm,or_left_comm]

/-- No injective affine placement has exactly the collinear triples prescribed
by the eight padded blocks. `on` gives all required collinearities; `off`
forbids every three-label collinearity absent from the finite table. -/
theorem faithful_impossible (P : Fin 17 → ℝ²) (inj : Function.Injective P)
    (on : ∀ i,Collinear ℝ (P '' (block i:Set (Fin 17))))
    (off : ∀ Q : Finset (Fin 17),Q.card=3 → (¬∃ i,Q⊆block i) →
      ¬Collinear ℝ (P '' (Q:Set (Fin 17)))) : False := by
  have absent (a b c : Fin 17) (size : ({a,b,c}:Finset (Fin 17)).card=3)
      (missing : ¬∃ i,({a,b,c}:Finset (Fin 17))⊆block i) :
      ¬Collinear ℝ ({P a,P b,P c}:Set ℝ²) := by
    have h := off {a,b,c} size missing
    simpa [Set.image_insert_eq,Set.image_singleton] using h
  have hx := absent 0 4 3 (by decide) (by decide)
  have hy := absent 0 5 3 (by decide) (by decide)
  have hz := absent 1 5 4 (by decide) (by decide)
  have axis := absent 6 7 8 (by decide) (by decide)
  apply axis
  apply pappus (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) (P 7) (P 8)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  · exact table_line P inj on 0 0 1 2 (by decide) (by decide) (by decide) (by decide)
  · exact table_line P inj on 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
  · exact table_line P inj on 2 0 4 6 (by decide) (by decide) (by decide) (by decide)
  · exact table_line P inj on 3 3 1 6 (by decide) (by decide) (by decide) (by decide)
  · exact table_line P inj on 4 0 5 7 (by decide) (by decide) (by decide) (by decide)
  · exact table_line P inj on 5 3 2 7 (by decide) (by decide) (by decide) (by decide)
  · exact table_line P inj on 6 1 5 8 (by decide) (by decide) (by decide) (by decide)
  · exact table_line P inj on 7 4 2 8 (by decide) (by decide) (by decide) (by decide)
  · exact different_of_off P 0 4 3 1 hx
  · exact different_of_off P 0 5 3 2 hy
  · exact different_of_off P 1 5 4 2 hz
  · exact inj.ne (by decide)

end H2PappusAffine
#print axioms H2PappusAffine.pappus
#print axioms H2PappusAffine.faithful_impossible



