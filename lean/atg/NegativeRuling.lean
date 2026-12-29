import RelativeFactor
import RelativePicardP1
import NegativeSectionP1

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅
      ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hneg : weight (primeLine (s (genericPoint B))) (s (genericPoint B)) < 0)

include dim w hp hs he hf hneg

theorem negative_ruling_preserved :
    ∃ g : B ⟶ B, IsFinite g ∧ IsDominant g ∧ g ≫ ρ = ρ ∧ f ≫ p = p ≫ g := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := IsProjective.isProper p
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have hs' : Function.Surjective (⇑p) := fun y => ⟨s y,by rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hs'.denseRange⟩
  let x := s (genericPoint B)
  have hx : Order.height x = 1 := by
    rw [show x = s (genericPoint B) from rfl,s.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint B)
      (fun z => genericPoint_specializes z)).symm.trans (dim_curve w))
  have hr : range (⇑s) = closure {x} := by
    have hh := (genericPoint_spec B).image s.continuous
    rw [image_univ,s.isClosedMap.isClosed_range.closure_eq] at hh
    exact hh.symm
  have : AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) := inferInstance
  have hrel (L : X.Line) : ∃ m : ℤ, ∃ N : B.Line,
      ((primeLine x)^m * p.lineMap N).Isomorphic L := by
    obtain ⟨N,m,hL⟩ := relative_picard_of_p1 π dim ρ w p hp s hs hx hr e he L
    exact ⟨m,N,hL⟩
  obtain ⟨g,hg,hc⟩ := negative_section_factor π dim ρ w p hp s hs hx hr f hf hneg hrel
  have : IsDominant (p ≫ g) := hc ▸ inferInstanceAs (IsDominant (f ≫ p))
  have : IsDominant g := IsDominant.of_comp p g
  have : IsProper (g ≫ ρ) := hg.symm ▸ inferInstance
  have : IsProper g := IsProper.of_comp g ρ
  have := surjective_of_isDominant_of_isClosed_range g g.isClosedMap.isClosed_range
  have : Nontrivial B := nontrivial_of_dim (by rw [dim_curve w]; decide)
  obtain ⟨a,b,hab⟩ := exists_pair_ne B
  obtain ⟨u,hu⟩ := g.surjective a
  obtain ⟨v,hv⟩ := g.surjective b
  have hnc : ∃ u v : B, g u ≠ g v := ⟨u,v,by rw [hu,hv]; exact hab⟩
  have hg' := curve_map_nonconstant ρ w ρ w g hg hnc
  exact ⟨g,hg'.1,hg'.2,hg,hc⟩

end DML.Ramification
