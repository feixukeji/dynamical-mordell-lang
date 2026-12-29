module

public import OAI.NumberTheory.Vojta.Geometry.Lang.CurveDegree
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.Properties
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big

/-! The inequality of §2, expressed using the degree of the canonical
line bundle on the source curve. The integer is uniform in C and f. -/
@[expose] public section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace DML
attribute [local instance low] IsProjective.isProper

def UniformCanonicalBound {k : Type} [Field k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) (H : X.Line) : Prop :=
  ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ n : ℕ, 0 < n ∧
    ∀ {C : Scheme.{0}} (f : C ⟶ X) [GeometricallyIntegral (f ≫ π)]
      [SmoothOfRelativeDimension 1 (f ≫ π)] [IsProjective (f ≫ π)],
      (∃ x y, f x ≠ f y) → ¬ Set.range f ⊆ Z →
      Lang.geomDegree (f ≫ π) (f.lineMap H) ≤
        n * Lang.geomDegree (f ≫ π) (canonical (f ≫ π))

theorem canonical_bound_of_input (exc : ExceptionalLocusTheorem)
    {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} (π : X ⟶ Sp k)
    [GeometricallyIntegral π] [IsProjective π] (hg : GeomLogGeneral π ∅)
    {H : X.Line} (ha : H.IsAmple) : UniformCanonicalBound π H := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have e := (exc π isClosed_empty (Set.empty_ne_univ (α := X))).props hg
  obtain ⟨n,hn,hs⟩ := e.slope ha
  refine ⟨exceptional π ∅,e.closed,e.ne_univ,n,hn,?_⟩
  intro C f hgeom hsm hproj hnc he
  have := GeometricallyIntegral.isIntegral_of_subsingleton (f ≫ π)
  have := IsProper.of_comp f π
  have := Lang.curve_finMap (f ≫ π) f hnc
  have := Lang.curve_nontrivial (f ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (f ≫ π)
  have hsnc := Lang.curve_snc (f ≫ π) (isClosed_empty.preimage f.continuous)
    (by rw [Set.preimage_empty]; exact Set.empty_ne_univ)
  have havoids : f ⁻¹' exceptional π ∅ ≠ Set.univ := by
    intro h
    apply he
    rintro _ ⟨x,rfl⟩
    exact h.ge (Set.mem_univ x)
  have hq := hs f hsnc (ha.pull_affine f).big havoids
  have ecan : (logCanonical (f ≫ π) (f ⁻¹' ∅)).Isomorphic (canonical (f ≫ π)) := by
    rw [Set.preimage_empty, logCanonical]
    exact ((LineBundle.Isomorphic.refl _).mul boundaryLine_empty).trans (by rw [mul_one])
  have hq' : QEff (canonical (f ≫ π) ^ n / f.lineMap H) := by
    rw [div_eq_mul_inv] at hq ⊢
    exact hq.of_isomorphic ((ecan.pow n).mul (LineBundle.Isomorphic.refl _))
  rw [← Lang.geomDegree_pow]
  exact Lang.geomDegree_mono _ hq'

end DML
