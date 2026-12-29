import StrictDirections

/-! A geometric line may return only under a power. It suffices
to check its exceptional points. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [CharZero K]
open DML.Extension
variable (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (g : space (AlgebraicClosure K) ⟶ space (AlgebraicClosure K))
    (hg : g ≫ base (AlgebraicClosure K) = base (AlgebraicClosure K))
    (he : g ≫ dropPlane (geomBase K) = dropPlane (geomBase K) ≫ f)

include hf hd hp hg he

theorem geometric_full_returns
    (hr : ∀ p ∈ maximalCycles g d, ∃ n : ℕ, 0 < n ∧ (⇑g)^[n] p = p ∧
      localIdeal g p n ≤ maximalIdeal ((space (AlgebraicClosure K)).Os p)^(d^n)) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨p,hm,hs⟩ := geometric_strict_cycle f hf hd hp bad g hg he
  obtain ⟨n,hn,hr',ho⟩ := hr p hm
  exact hs n hn hr' ho

variable (l : Line (AlgebraicClosure K)) {a : ℕ} (ha : 0 < a)
    (hl : (⇑(morphismIterate g a)) ⁻¹' l.carrier = l.carrier)

include ha hl

theorem geometric_returning_line_field
    (hr : ∀ p ∈ l.carrier, p ∈ exceptionalPoints g → ∃ n : ℕ, 0 < n ∧ (⇑g)^[n] p = p ∧
      localIdeal g p n ≤ maximalIdeal ((space (AlgebraicClosure K)).Os p)^(d^n)) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨p,hlp,hm,hs⟩ := geometric_returning_line_strict f hf hd hp bad g hg he l a ha hl
  obtain ⟨n,hn,hr',ho⟩ := hr p hlp (maximal_subset _ _ hm)
  exact hs n hn hr' ho

theorem geometric_returning_line_obstruction (bad : ¬ FieldDML (base K) f hf) :
    ∃ p ∈ l.carrier, p ∈ maximalCycles g d ∧ StrictReturns g p d ∧
      (∀ n : ℕ, 0 < n → ¬ Pencil (morphismIterate g n) p (d^n)) ∧
      ∀ m : Line (AlgebraicClosure K), p ∈ m.carrier → ∀ b : ℕ, 0 < b →
        (⇑(morphismIterate g b)) ⁻¹' m.carrier = m.carrier → l.carrier = m.carrier := by
  obtain ⟨_,_,_⟩ := failure_expands f hf bad
  have sq := dynamic_square (base K) _ _ _ (plane_square (geomBase K)) f hf g hg he
  have : IsFinite g := MorphismProperty.of_isPullback sq (inferInstance : IsFinite f)
  have : AlgebraicGeometry.Surjective g :=
    MorphismProperty.of_isPullback sq (inferInstance : AlgebraicGeometry.Surjective f)
  have : IsDominant g := ⟨g.surjective.denseRange⟩
  have gp := change_weight f hp _ g he
  obtain ⟨p,hlp,hm,hs⟩ := geometric_returning_line_strict f hf hd hp bad g hg he l a ha hl
  exact ⟨p,hlp,hm,hs,fun _ h => hs.no_pencil hg hd gp hm.1 h,
    fun m hmp _ hb hmb => hs.unique_line hg hd gp hm l m hlp hmp ha hb hl hmb⟩

theorem geometric_line_intersections
    (hr : ∀ p ∈ l.carrier, p ∈ exceptionalPoints g →
      ∃ m : Line (AlgebraicClosure K), p ∈ m.carrier ∧ l.carrier ≠ m.carrier ∧
        ∃ b : ℕ, 0 < b ∧ (⇑(morphismIterate g b)) ⁻¹' m.carrier = m.carrier) :
    FieldDML (base K) f hf := by
  by_contra bad
  obtain ⟨p,hlp,hm,_,_,hu⟩ := geometric_returning_line_obstruction f hf hd hp g hg he l ha hl bad
  obtain ⟨m,hmp,hne,b,hb,hmb⟩ := hr p hlp (maximal_subset _ _ hm)
  exact hne (hu m hmp b hb hmb)

end DML.ProjectivePlane
