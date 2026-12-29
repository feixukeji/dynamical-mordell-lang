import ZeroCanonicalTrivialization
import FibrationActualDegree
import SurjectiveFieldDML

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem ruled_map_lift {K : Type} [Field K]
    {X B D : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral D]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (a : D ⟶ B) [IsFinite a] [IsProjective (a ≫ ρ)] (wa : SmoothN (a ≫ ρ) 1)
    (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) (G : D ⟶ D)
    (hG : G ≫ a = a ≫ g) (hc : f ≫ p = p ≫ g) (hg : g ≫ ρ = ρ) :
    ∃ F : (pullback p a : Scheme) ⟶ (pullback p a : Scheme),
      IsFinite F ∧ IsDominant F ∧
      F ≫ pullback.fst p a = pullback.fst p a ≫ f ∧
      F ≫ pullback.snd p a = pullback.snd p a ≫ G ∧
      F ≫ pullback.snd p a ≫ a ≫ ρ = pullback.snd p a ≫ a ≫ ρ := by
  let j := pullback.fst p a
  let q := pullback.snd p a
  let τ := q ≫ a ≫ ρ
  obtain ⟨_,hproj,hτ,hτdim⟩ := ruled_cover_surface π dim ρ w p hp a wa
  have : Smooth τ := hτ.smooth
  have : IsProjective τ := hproj
  have := IsProjective.isProper τ
  have := LocallyOfFiniteType.isLocallyNoetherian τ
  have : IsFinite j := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p a).flip inferInstance
  let F := pullback.map p a p a f G g hc.symm hG.symm
  have hF₁ : F ≫ j = j ≫ f := by simp [F,j]
  have hF₂ : F ≫ q = q ≫ G := by simp [F,q]
  have hFτ : F ≫ τ = τ := by
    dsimp [τ]
    rw [← Category.assoc F q, hF₂, Category.assoc, ← Category.assoc G a, hG, Category.assoc,
      hg]
  have : IsFinite (F ≫ j) := hF₁.symm ▸ inferInstanceAs (IsFinite (j ≫ f))
  have : IsFinite F := IsFinite.of_comp F j
  have : Flat F := F.flat_of_smooth_lqf τ τ (fun _ => by rw [hτ.rdim,hτ.rdim])
  have : LocallyOfFinitePresentation F := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : AlgebraicGeometry.Surjective F := finite_flat_surjective_connected F
  exact ⟨F,inferInstance,⟨F.surjective.denseRange⟩,hF₁,hF₂,hFτ⟩

end DML.Ramification
