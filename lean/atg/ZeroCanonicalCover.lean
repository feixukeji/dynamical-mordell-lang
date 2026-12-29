import ZeroCanonicalHorizontal
import ThreeCurveCover
import FiniteCurveProjection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    {y : B} (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (pullback p i : Scheme) ≅ source K)
    (he : e.hom ≫ lineBase K = pullback.snd p i)
    (hrel : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L)

include dim w hp hs hx hr hy he hrel

theorem zero_canonical_finite_map {z : X} (hz : z ∈ ZeroPrime (canonical p)) :
    IsDominant (incl z ≫ p) ∧ IsFinite (incl z ≫ p) := by
  have hgen := zero_canonical_horizontal π dim ρ w p hp s hs hx hr hy i e he hrel hz
  have : IsDominant (incl z ≫ p) :=
    ⟨fun b => (genericPoint_specializes b).mem_closed isClosed_closure
      (subset_closure ⟨genericPoint (locus z),by rw [Scheme.Hom.comp_apply,locus_generic,hgen]⟩)⟩
  have := IsProjective.of_isClosedImmersion (incl z)
  have := IsProjective.comp (incl z) π
  exact ⟨inferInstance,dominant_curve_finite (incl z ≫ π) (locus_dim z hz.1) ρ
    (dim_curve w) (incl z ≫ p) (by rw [Category.assoc,hp])⟩

set_option backward.isDefEq.respectTransparency false in
theorem zero_canonical_three_cover {z₀ z₁ z₂ : X}
    (hz₀ : z₀ ∈ ZeroPrime (canonical p)) (hz₁ : z₁ ∈ ZeroPrime (canonical p))
    (hz₂ : z₂ ∈ ZeroPrime (canonical p))
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂) :
    ∃ (D : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral D) (a : D ⟶ B),
      IsFinite a ∧ IsDominant a ∧ IsProjective (a ≫ ρ) ∧ SmoothN (a ≫ ρ) 1 ∧
      ∃ (v₀ : D ⟶ X) (v₁ : D ⟶ X) (v₂ : D ⟶ X),
        v₀ ≫ p = a ∧ v₁ ≫ p = a ∧ v₂ ≫ p = a ∧
        Disjoint (range (⇑v₀)) (range (⇑v₁)) ∧
        Disjoint (range (⇑v₀)) (range (⇑v₂)) ∧
        Disjoint (range (⇑v₁)) (range (⇑v₂)) ∧
        range (⇑v₀) ⊆ closure {z₀} ∧ range (⇑v₁) ⊆ closure {z₁} ∧
        range (⇑v₂) ⊆ closure {z₂} ∧
        (Etale (incl z₀ ≫ p) → Etale (incl z₁ ≫ p) → Etale (incl z₂ ≫ p) → Etale a) := by
  obtain ⟨_,_⟩ := zero_canonical_finite_map π dim ρ w p hp s hs hx hr hy i e he hrel hz₀
  obtain ⟨_,_⟩ := zero_canonical_finite_map π dim ρ w p hp s hs hx hr hy i e he hrel hz₁
  obtain ⟨_,_⟩ := zero_canonical_finite_map π dim ρ w p hp s hs hx hr hy i e he hrel hz₂
  obtain ⟨D,_,a,ha,haa,hproj,hsmooth,v₀,v₁,v₂,b₀,b₁,b₂,het⟩ :=
    three_curve_cover ρ (dim_curve w) (incl z₀ ≫ p) (incl z₁ ≫ p) (incl z₂ ≫ p)
  have hsub (z : X) (v : D ⟶ locus z) : range (⇑(v ≫ incl z)) ⊆ closure {z} :=
    fun t ⟨d,hd⟩ => (locus_range z).le (show t ∈ range (⇑(incl z)) from ⟨v d,hd⟩)
  refine ⟨D,inferInstance,a,ha,haa,hproj,hsmooth,
    v₀ ≫ incl z₀,v₁ ≫ incl z₁,v₂ ≫ incl z₂,
    by rw [Category.assoc,b₀],by rw [Category.assoc,b₁],by rw [Category.assoc,b₂],?_,?_,?_,hsub z₀ v₀,hsub z₁ v₁,hsub z₂ v₂,het w.smooth⟩
  · exact (zero_canonical_disjoint π dim ρ w p hp s hs hx hr hy i e he hrel hz₀ hz₁ h01).mono
      (hsub z₀ v₀) (hsub z₁ v₁)
  · exact (zero_canonical_disjoint π dim ρ w p hp s hs hx hr hy i e he hrel hz₀ hz₂ h02).mono
      (hsub z₀ v₀) (hsub z₂ v₂)
  · exact (zero_canonical_disjoint π dim ρ w p hp s hs hx hr hy i e he hrel hz₁ hz₂ h12).mono
      (hsub z₁ v₁) (hsub z₂ v₂)

end DML.Ramification
