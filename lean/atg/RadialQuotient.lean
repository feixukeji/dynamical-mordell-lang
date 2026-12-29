module

public import RadialProducts

/-! A logarithmic derivative common to the whole pencil. A prime
factor of a fixed nonzero element can belong to at most one member
of the affine family of directions. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open IsLocalRing DML.Ramification

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]
namespace Radial
open Set
variable [IsDomain R] [UniqueFactorizationMonoid R]

omit [IsLocalRing R] in
theorem finite_directions (ι : K →+* R) (s t : R)
    (hc : ∀ q, Prime q → q ∣ s → q ∣ t → False)
    (w : R) (hw : w ≠ 0) :
    {c : K | ∃ q, Prime q ∧ q ∣ w ∧ q ∣ s + ι c * t}.Finite := by
  induction w using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hw rfl).elim
  | h₂ u hu =>
    apply (finite_empty (α := K)).subset
    rintro c ⟨q,hq,hqu,_⟩
    exact (not_isUnit_of_not_isUnit_dvd hq.not_isUnit hqu hu).elim
  | h₃ a p ha hp ih =>
    have sub : {c : K | p ∣ s + ι c * t}.Subsingleton := by
      intro c hc' b hb'
      change p ∣ s + ι c * t at hc'
      change p ∣ s + ι b * t at hb'
      by_contra hne
      have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map ι
      have ht : p ∣ t := by
        apply hu.dvd_mul_left.mp
        rw [map_sub,sub_mul,show ι c * t - ι b * t = (s + ι c * t) - (s + ι b * t) by ring]
        exact dvd_sub hc' hb'
      apply hc p hp _ ht
      simpa using dvd_sub hc' (dvd_mul_of_dvd_right ht (ι c))
    apply (sub.finite.union (ih ha)).subset
    rintro c ⟨q,hq,hqa,hqd⟩
    rcases hq.dvd_or_dvd hqa with he|he
    · exact Or.inl ((hq.irreducible.dvd_symm hp.irreducible he).trans hqd)
    · exact Or.inr ⟨q,hq,he,hqd⟩

variable {ι : K →+* R} {x y : R} {D : R → R} (r : Radial ι x y D)
include r

theorem proportional [Infinite K] (s t : R)
    (hc : ∀ q, Prime q → q ∣ s → q ∣ t → False)
    (hn : ∀ c : K, ¬ IsUnit (s + ι c * t))
    (hs : ∀ c : K, s + ι c * t ≠ 0)
    (h : ∀ c : K, s + ι c * t ∣ D (s + ι c * t)) :
    D s * t = s * D t := by
  by_contra he
  apply (Set.infinite_univ (α := K)).not_finite
  apply (finite_directions ι s t hc _ (sub_ne_zero.mpr he)).subset
  intro c _
  obtain ⟨q,hq,hq'⟩ := WfDvdMonoid.exists_irreducible_factor (hn c) (hs c)
  refine ⟨q,UniqueFactorizationMonoid.irreducible_iff_prime.mp hq,hq'.trans ?_,hq'⟩
  rw [show D s * t - s * D t = D (s + ι c * t) * t - (s + ι c * t)*D t by
    rw [r.rule.add,r.rule.mul,r.const]; ring]
  exact dvd_sub (dvd_mul_of_dvd_left (h c) _) (dvd_mul_right ..)

end Radial

end DML.ProjectivePlane
