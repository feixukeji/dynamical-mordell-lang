import ZeroCanonicalEtale
import ThreeSectionsTrivialization

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (eη : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (heη : eη.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hF : ∀ (i : Sp K ⟶ B), i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)

include dim w hp hs heη hF

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem zero_canonical_etale_trivialization (hinf : (ZeroPrime (canonical p)).Infinite) :
    (∀ z ∈ ZeroPrime (canonical p), Etale (incl z ≫ p)) ∧
    ∃ (D : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral D) (a : D ⟶ B),
      IsFinite a ∧ IsDominant a ∧ Etale a ∧
      IsProjective (a ≫ ρ) ∧ SmoothN (a ≫ ρ) 1 ∧
      ∃ E : (pullback p a : Scheme) ≅ (pullback (a ≫ ρ) (lineBase K) : Scheme),
        E.hom ≫ pullback.fst (a ≫ ρ) (lineBase K) = pullback.snd p a := by
  classical
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have hsur : Function.Surjective (⇑p) := fun b => ⟨s b,by rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hsur.denseRange⟩
  obtain ⟨hx,hr⟩ := section_prime_data ρ w s
  have : AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) := inferInstance
  have hrel (L : X.Line) : ∃ (m : ℤ) (N : B.Line),
      ((primeLine (s (genericPoint B)))^m * p.lineMap N).Isomorphic L := by
    obtain ⟨N,m,hL⟩ := relative_picard_of_p1 π dim ρ w p hp s hs hx hr eη heη L
    exact ⟨m,N,hL⟩
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  let i := pointOfClosedPoint ρ y hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  obtain ⟨e,he⟩ := hF i hi
  obtain ⟨z₀,hz₀,z₁,hz₁,z₂,hz₂,h01,h02,h12⟩ := infinite_has_three hinf
  obtain ⟨D,_,a,_,_,_,wa,v₀,v₁,v₂,b₀,b₁,b₂,d01,d02,d12,hsub₀,hsub₁,hsub₂,haet⟩ :=
    zero_canonical_three_cover π dim ρ w p hp s hs hx hr hy i e he hrel hz₀ hz₁ hz₂ h01 h02 h12
  let q := pullback.snd p a
  let δ := a ≫ ρ
  let τ := q ≫ δ
  obtain ⟨_,hproj,hτ,hτdim⟩ := ruled_cover_surface π dim ρ w p hp a wa
  have : Smooth τ := hτ.smooth
  have : IsProjective τ := hproj
  have : IsProjective δ := inferInstanceAs (IsProjective (a ≫ ρ))
  have : IsProjective q := IsProjective.of_isPullback (IsPullback.of_hasPullback p a) inferInstance
  have : Smooth q := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p a) inferInstance
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.snd p a))
  obtain ⟨s₀,s₁,s₂,_,_,_,hs₀,hs₁,hs₂,hs01,hs02,hs12,hs₀',hs₁',hs₂'⟩ :=
    ruled_cover_sections p a v₀ v₁ v₂ b₀ b₁ b₂ d01 d02 d12
  obtain ⟨e',he'⟩ := ruled_generic_change p a eη heη
  have hF' (j : Sp K ⟶ D) [IsClosedImmersion j] (hj : j ≫ δ = 𝟙 _) :
      ∃ e : (pullback q j : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd q j :=
    ruled_rational_change p a ρ j hF hj
  obtain ⟨b,E,hE,hEb,k₁,k₂,hk₁,hk₂,hk₁',hk₂'⟩ :=
    three_sections_trivialization τ hτdim δ wa q rfl s₀ s₁ s₂ hs₀ hs₁ hs₂ hs01 hs02 hs12 e' he' hF'
  have hA (z : X) (hz : z ∈ ZeroPrime (canonical p)) : Etale (incl z ≫ p) :=
    zero_canonical_etale_of_cover π dim ρ w p hp s hs hx hr hy i e he hrel a E hE s₁ s₂ hs₁ hs₂
      k₁ k₂ hk₁ hk₂ (by rw [hEb]; exact hk₁') (by rw [hEb]; exact hk₂') hz₁ hz₂ h12 (hs₁'.symm ▸ hsub₁) (hs₂'.symm ▸ hsub₂) hz
  exact ⟨hA,D,inferInstance,a,inferInstance,inferInstance,haet (hA z₀ hz₀) (hA z₁ hz₁) (hA z₂ hz₂),
    inferInstance,wa,E,hE⟩

end DML.Ramification
