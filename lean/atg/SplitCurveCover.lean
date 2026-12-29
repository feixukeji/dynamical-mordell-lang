import SplitComponentIso
import FiniteCurveReducedChange

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem split_curve_cover {K : Type} [Field K] [CharZero K]
    {C B : Scheme.{0}} [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp K) [IsProjective ρ] (b : SmoothN ρ 1)
    (f : C ⟶ B) [IsFinite f] [IsDominant f] :
    ∃ (D : Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral D) (g : D ⟶ B)
      (u : Fin (coverDegree f) → (D ⟶ C)), IsFinite g ∧ IsDominant g ∧
      IsProjective (g ≫ ρ) ∧ SmoothN (g ≫ ρ) 1 ∧ SplitFamily f g u ∧
      Function.Injective u ∧ AlgebraicGeometry.IsReduced (pullback f g : Scheme) ∧
      (∀ x : (pullback f g : Scheme), closure {x} ∈ irreducibleComponents (pullback f g : Scheme) →
        IsIso (incl x ≫ pullback.snd f g)) := by
  classical
  obtain ⟨D,hD,g,u,hg,hgd,hp,hs,hu,hi⟩ := full_splitting_family ρ b f
  let _ := hD
  have : IsFinite g := hg
  have : IsDominant g := hgd
  have : Flat f := flat_curve_target b f
  have : AlgebraicGeometry.IsReduced (pullback f g : Scheme) :=
    finite_curve_reduced_change ρ b f g
  let q := pullback.snd f g
  have : IsFinite q := inferInstanceAs (IsFinite (pullback.snd f g))
  have : Flat q := MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g) inferInstance
  let v (i : Fin (coverDegree f)) : D ⟶ (pullback f g : Scheme) :=
    pullback.lift (u i) (𝟙 _) ((hu.common i).trans (Category.id_comp _).symm)
  have hv (i) : v i ≫ q = 𝟙 _ := pullback.lift_snd ..
  have hv' (i) : v i ≫ pullback.fst f g = u i := pullback.lift_fst ..
  have hvi : Function.Injective v := by
    intro i j h
    apply hi
    rw [← hv',← hv',h]
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hr (y : D) : q.finrank y = coverDegree f := by
    dsimp only [q]
    rw [Scheme.Hom.finrank_pullback_snd,rank_eq_degree]
  have hcover := sections_cover_finite_flat q hr v hv hvi
  refine ⟨D,hD,g,u,hg,hgd,hp,hs,hu,hi,inferInstance,?_⟩
  intro x hx
  exact split_component_projection_iso q v hv hcover x hx

end DML.Ramification
