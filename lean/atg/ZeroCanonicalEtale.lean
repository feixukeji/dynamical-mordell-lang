import ThreeZeroPrimes
import RuledCoverEtale

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B D : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral D]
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

set_option backward.isDefEq.respectTransparency false in
theorem zero_canonical_etale_of_cover
    (a : D ⟶ B) [IsFinite a] [IsDominant a] [IsProjective (a ≫ ρ)]
    (E : (pullback p a : Scheme) ≅ (pullback (a ≫ ρ) (lineBase K) : Scheme))
    (hE : E.hom ≫ pullback.fst (a ≫ ρ) (lineBase K) = pullback.snd p a)
    (t₁ t₂ : D ⟶ (pullback p a : Scheme))
    (h₁ : t₁ ≫ pullback.snd p a = 𝟙 _) (h₂ : t₂ ≫ pullback.snd p a = 𝟙 _)
    (k₁ k₂ : Sp K ⟶ source K) (hk₁ : k₁ ≫ lineBase K = 𝟙 _) (hk₂ : k₂ ≫ lineBase K = 𝟙 _)
    (hk₁' : t₁ ≫ E.hom ≫ pullback.snd (a ≫ ρ) (lineBase K) = (a ≫ ρ) ≫ k₁)
    (hk₂' : t₂ ≫ E.hom ≫ pullback.snd (a ≫ ρ) (lineBase K) = (a ≫ ρ) ≫ k₂)
    {z₁ z₂ : X} (hz₁ : z₁ ∈ ZeroPrime (canonical p)) (hz₂ : z₂ ∈ ZeroPrime (canonical p))
    (hneq : z₁ ≠ z₂)
    (hsub₁ : range (⇑(t₁ ≫ pullback.fst p a)) ⊆ closure {z₁})
    (hsub₂ : range (⇑(t₂ ≫ pullback.fst p a)) ⊆ closure {z₂})
    {z : X} (hz : z ∈ ZeroPrime (canonical p)) :
    Etale (incl z ≫ p) := by
  obtain ⟨_,_⟩ := zero_canonical_finite_map π dim ρ w p hp s hs hx hr hy i e he hrel hz
  by_cases hh : z = z₁
  · subst z
    have hd := zero_canonical_disjoint π dim ρ w p hp s hs hx hr hy i e he hrel hz₂ hz₁ hneq.symm
    exact etale_curve_of_trivial_cover ρ w p a (incl z₁) E hE t₂ h₂ k₂ hk₂ hk₂'
      (hd.mono hsub₂ (locus_range z₁).le)
  · have hd := zero_canonical_disjoint π dim ρ w p hp s hs hx hr hy i e he hrel hz₁ hz (Ne.symm hh)
    exact etale_curve_of_trivial_cover ρ w p a (incl z) E hE t₁ h₁ k₁ hk₁ hk₁'
      (hd.mono hsub₁ (locus_range z).le)

end DML.Ramification
