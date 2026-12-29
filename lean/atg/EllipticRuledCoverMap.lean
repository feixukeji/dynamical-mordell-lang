import EtaleCoverCanonical
import EllipticProductCoverDML

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
theorem ruled_trivial_cover_map {K : Type} [Field K]
    {X B D : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral D]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (a : D ⟶ B) [IsFinite a] [IsDominant a] [IsProjective (a ≫ ρ)] (wa : SmoothN (a ≫ ρ) 1)
    (E : (pullback p a : Scheme) ≅ (pullback (a ≫ ρ) (lineBase K) : Scheme))
    (hE : E.hom ≫ pullback.fst (a ≫ ρ) (lineBase K) = pullback.snd p a)
    (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) (G : D ⟶ D)
    (hG : G ≫ a = a ≫ g) (hc : f ≫ p = p ≫ g) (hg : g ≫ ρ = ρ) :
    ∃ (j : (pullback (a ≫ ρ) (lineBase K) : Scheme) ⟶ X)
      (H : (pullback (a ≫ ρ) (lineBase K) : Scheme) ⟶ (pullback (a ≫ ρ) (lineBase K) : Scheme)),
      IsFinite j ∧ AlgebraicGeometry.Surjective j ∧ IsFinite H ∧ IsDominant H ∧
      j ≫ π = pullback.fst (a ≫ ρ) (lineBase K) ≫ a ≫ ρ ∧
      H ≫ j = j ≫ f ∧
      H ≫ pullback.fst (a ≫ ρ) (lineBase K) = pullback.fst (a ≫ ρ) (lineBase K) ≫ G := by
  let q := pullback.snd p a
  let r := pullback.fst p a
  let d := pullback.fst (a ≫ ρ) (lineBase K)
  obtain ⟨F,_,_,hF₁,hF₂,hFτ⟩ := ruled_map_lift π dim ρ w p hp a wa f g G hG hc hg
  let j := E.inv ≫ r
  let H := E.inv ≫ F ≫ E.hom
  have : IsFinite r := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p a).flip inferInstance
  have : AlgebraicGeometry.Surjective a :=
    surjective_of_isDominant_of_isClosed_range a a.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective r :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p a).flip inferInstance
  have hei : E.inv ≫ q = d := by
    change E.inv ≫ pullback.snd p a = pullback.fst (a ≫ ρ) (lineBase K)
    rw [← hE,Iso.inv_hom_id_assoc]
  refine ⟨j,H,inferInstance,inferInstance,inferInstance,inferInstance,?_,?_,?_⟩
  · dsimp [j]
    rw [Category.assoc,← hp,← Category.assoc r p, pullback.condition, Category.assoc,
      ← Category.assoc,hei]
  · simp only [H,j,Category.assoc,Iso.hom_inv_id_assoc]
    change E.inv ≫ F ≫ pullback.fst p a = E.inv ≫ pullback.fst p a ≫ f
    rw [hF₁]
  · dsimp [H]
    rw [Category.assoc,Category.assoc,hE,hF₂,← Category.assoc E.inv]
    exact congrArg (fun k => k ≫ G) hei

end DML.Ramification
