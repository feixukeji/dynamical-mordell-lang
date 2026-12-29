import ZeroCanonicalCover
import RuledFibreChange

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane

variable {K : Type} [Field K] {X B D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral D]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (a : D ⟶ B) [IsProjective (a ≫ ρ)] (wa : SmoothN (a ≫ ρ) 1)

include dim w hp wa in
set_option backward.isDefEq.respectTransparency false in
theorem ruled_cover_surface :
    ∃ (_ : AlgebraicGeometry.IsIntegral (pullback p a : Scheme)),
      IsProjective (pullback.snd p a ≫ a ≫ ρ) ∧
      SmoothN (pullback.snd p a ≫ a ≫ ρ) 2 ∧
      topologicalKrullDim (pullback p a : Scheme) = 2 := by
  have := IsProjective.isProper (a ≫ ρ)
  have := LocallyOfFiniteType.isLocallyNoetherian (a ≫ ρ)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (a ≫ ρ)
  let q := pullback.snd p a
  have sq : IsPullback (pullback.fst p a) q p a := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : Smooth q := MorphismProperty.of_isPullback sq (inferInstance : Smooth p)
  have : AlgebraicGeometry.IsIntegral (pullback p a : Scheme) := inferInstance
  have := wa.smooth
  have hτ : SmoothN (q ≫ a ≫ ρ) 2 := ⟨inferInstance, fun z => by
    rw [Scheme.Hom.rdim_comp, wa.rdim, Scheme.Hom.rdim_baseChange sq,
      fibration_rdim π dim ρ w p hp]⟩
  exact ⟨inferInstance,inferInstance,hτ,dim_surface hτ⟩

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral D] [Smooth π]
    [Smooth p] [GeometricallyIntegral p] [IsProjective (a ≫ ρ)] in
theorem ruled_cover_sections (v₀ v₁ v₂ : D ⟶ X)
    (h₀ : v₀ ≫ p = a) (h₁ : v₁ ≫ p = a) (h₂ : v₂ ≫ p = a)
    (h01 : Disjoint (range (⇑v₀)) (range (⇑v₁)))
    (h02 : Disjoint (range (⇑v₀)) (range (⇑v₂)))
    (h12 : Disjoint (range (⇑v₁)) (range (⇑v₂))) :
    ∃ (s₀ s₁ s₂ : D ⟶ (pullback p a : Scheme)),
      IsClosedImmersion s₀ ∧ IsClosedImmersion s₁ ∧ IsClosedImmersion s₂ ∧
      s₀ ≫ pullback.snd p a = 𝟙 _ ∧ s₁ ≫ pullback.snd p a = 𝟙 _ ∧
      s₂ ≫ pullback.snd p a = 𝟙 _ ∧
      Disjoint (range (⇑s₀)) (range (⇑s₁)) ∧
      Disjoint (range (⇑s₀)) (range (⇑s₂)) ∧
      Disjoint (range (⇑s₁)) (range (⇑s₂)) ∧
      s₀ ≫ pullback.fst p a = v₀ ∧ s₁ ≫ pullback.fst p a = v₁ ∧
      s₂ ≫ pullback.fst p a = v₂ := by
  let u (v : D ⟶ X) (h : v ≫ p = a) : D ⟶ (pullback p a : Scheme) :=
    pullback.lift v (𝟙 _) (by rwa [Category.id_comp])
  have hu (v : D ⟶ X) (h : v ≫ p = a) : u v h ≫ pullback.snd p a = 𝟙 _ :=
    pullback.lift_snd ..
  have hu₁ (v : D ⟶ X) (h : v ≫ p = a) : u v h ≫ pullback.fst p a = v :=
    pullback.lift_fst ..
  have : IsProjective (pullback.snd p a) := IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  have := IsProjective.isProper (pullback.snd p a)
  have closed (v : D ⟶ X) (h : v ≫ p = a) : IsClosedImmersion (u v h) :=
    by
      have : IsClosedImmersion (u v h ≫ pullback.snd p a) := (hu v h).symm ▸ inferInstance
      exact IsClosedImmersion.of_comp (u v h) (pullback.snd p a)
  have disj (v v' : D ⟶ X) (h : v ≫ p = a) (h' : v' ≫ p = a)
      (hd : Disjoint (range (⇑v)) (range (⇑v'))) :
      Disjoint (range (⇑(u v h))) (range (⇑(u v' h'))) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨d,hd₀⟩ := hx
    obtain ⟨d',hd₁⟩ := hx'
    have e₀ : v d = pullback.fst p a x := by rw [← hu₁ v h,Scheme.Hom.comp_apply,hd₀]
    have e₁ : v' d' = pullback.fst p a x := by rw [← hu₁ v' h',Scheme.Hom.comp_apply,hd₁]
    exact disjoint_left.mp hd ⟨d,e₀⟩ ⟨d',e₁⟩
  exact ⟨u v₀ h₀,u v₁ h₁,u v₂ h₂,closed v₀ h₀,closed v₁ h₁,closed v₂ h₂,
    hu v₀ h₀,hu v₁ h₁,hu v₂ h₂,disj v₀ v₁ h₀ h₁ h01,disj v₀ v₂ h₀ h₂ h02,disj v₁ v₂ h₁ h₂ h12,hu₁ v₀ h₀,hu₁ v₁ h₁,hu₁ v₂ h₂⟩

end DML.Ramification
