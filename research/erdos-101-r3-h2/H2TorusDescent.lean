import Mathlib

namespace H2TorusDescent

section Descent

variable {G A K : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup K]

theorem scaled_kernel (f : G →+ A) (g : G →+ K) (M : ℕ)
    (kills : ∀ x, f x=0 → M • g x=0) :
    f.rangeRestrict.ker ≤ (M • g).ker := by
  rwa [AddMonoidHom.ker_rangeRestrict]

/-- The scaled second map descends exactly through the range of the first. -/
noncomputable def descend (f : G →+ A) (g : G →+ K) (M : ℕ)
    (kills : ∀ x, f x=0 → M • g x=0) : f.range →+ K :=
  f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective
    ⟨M • g,scaled_kernel f g M kills⟩

@[simp] theorem descend_apply (f : G →+ A) (g : G →+ K) (M : ℕ)
    (kills : ∀ x, f x=0 → M • g x=0) (x : G) :
    descend f g M kills (f.rangeRestrict x)=M • g x := by
  simp [descend,AddMonoidHom.liftOfSurjective]

theorem factorisation (f : G →+ A) (g : G →+ K) (M : ℕ)
    (kills : ∀ x, f x=0 → M • g x=0) :
    (descend f g M kills).comp f.rangeRestrict=M • g := by
  ext x
  exact descend_apply f g M kills x

theorem factorisation_unique (f : G →+ A) (g : G →+ K) (M : ℕ)
    (kills : ∀ x, f x=0 → M • g x=0) (h : f.range →+ K)
    (commutes : ∀ x,h (f.rangeRestrict x)=M • g x) :
    h=descend f g M kills := by
  ext y
  obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective y
  exact (commutes x).trans (descend_apply f g M kills x).symm

end Descent

section PairKernel

variable {G A B K : Type*} [AddCommGroup G] [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup K]

/-- The cardinality of a finite joint kernel is a valid annihilating scale.
For an infinite kernel Nat.card is zero, so the identity remains valid but
does not provide a positive scale. -/
theorem kernel_card_annihilates (f : G →+ A) (g : G →+ B) (x : G)
    (first : f x=0) (second : g x=0) :
    Nat.card ((f.prod g).ker) • x=0 := by
  let member : (f.prod g).ker := ⟨x,by change (f x,g x)=0; simp [first,second]⟩
  exact congrArg Subtype.val (card_nsmul_eq_zero' (x := member))

/-- A numerical bound on the joint-kernel size gives one common factorial
scale for every kernel with that bound. -/
theorem bounded_kernel_annihilates (f : G →+ A) (g : G →+ B) (K : ℕ)
    [Finite ((f.prod g).ker)] (bound : Nat.card ((f.prod g).ker)≤K)
    (x : G) (first : f x=0) (second : g x=0) :
    K.factorial • x=0 := by
  obtain ⟨c,eq⟩ := Nat.dvd_factorial (Nat.card_pos (α:=(f.prod g).ker)) bound
  rw [eq,mul_nsmul,
    kernel_card_annihilates f g x first second,nsmul_zero]

/-- Scaling the two outputs by M changes an M-annihilated joint kernel
to an M-squared-annihilated joint kernel. -/
theorem scaled_pair_kernel (f : G →+ A) (g : G →+ B) (M : ℕ)
    (kernel : ∀ x,f x=0 → g x=0 → M • x=0) (x : G)
    (first : M • f x=0) (second : M • g x=0) :
    (M*M) • x=0 := by
  have zero := kernel (M • x) (by simpa using first) (by simpa using second)
  simpa only [mul_nsmul] using zero

/-- Every auxiliary homomorphism, scaled by M squared, descends through
the pair of scaled observations. No choice of a subgroup of finite index
is needed. -/
theorem descend_scaled_pair (f : G →+ A) (g : G →+ B) (r : G →+ K) (M : ℕ)
    (kernel : ∀ x,f x=0 → g x=0 → M • x=0) :
    ∃ h : ((M • f).prod (M • g)).range →+ K,
      ∀ x,h (((M • f).prod (M • g)).rangeRestrict x)=(M*M) • r x := by
  let observations := (M • f).prod (M • g)
  have kills (x : G) (hx : observations x=0) : (M*M) • r x=0 := by
    have a : M • f x=0 := congrArg Prod.fst hx
    have b : M • g x=0 := congrArg Prod.snd hx
    have zero := scaled_pair_kernel f g M kernel x a b
    simpa using congrArg r zero
  exact ⟨descend observations r (M*M) kills,descend_apply observations r (M*M) kills⟩

end PairKernel

end H2TorusDescent

#print axioms H2TorusDescent.descend_apply
#print axioms H2TorusDescent.factorisation
#print axioms H2TorusDescent.factorisation_unique
#print axioms H2TorusDescent.scaled_pair_kernel
#print axioms H2TorusDescent.kernel_card_annihilates
#print axioms H2TorusDescent.bounded_kernel_annihilates
#print axioms H2TorusDescent.descend_scaled_pair
