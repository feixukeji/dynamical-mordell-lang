import RelativeCanonicalFiniteDML
import FibrationBaseFactor
import RelativePicardP1

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hF : ∀ (i : Sp K ⟶ B), i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hB : degree (canonical ρ) = 0)
    (hself : ∀ x : X, Order.height x = 1 → 0 ≤ weight (primeLine x) x)
    (hfin : (ZeroPrime (canonical p)).Finite)

include dim w hp hs he hF hf hB hself hfin

set_option maxHeartbeats 1800000 in
theorem elliptic_ruled_finite_zero_dml : FieldDML π f hf := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := IsProjective.isProper p
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have hs' : Function.Surjective (⇑p) := fun y => ⟨s y,by rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hs'.denseRange⟩
  have hFneg (i : Sp K ⟶ B) (hi : i ≫ ρ = 𝟙 _) :
      degree (canonical (pullback.snd p i)) < 0 := by
    have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
    obtain ⟨e',he'⟩ := hF i hi
    rw [relative_canonical_fibre_p1 p i e' he',p1_canonical_degree]
    decide
  obtain ⟨g,hg,hc⟩ := rational_fibration_factor π dim ρ w p hp s hs hB.ge hFneg f hf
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
  obtain ⟨_,_⟩ := curve_map_nonconstant ρ w ρ w g hg hnc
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
  let y := s (genericPoint B)
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  let i := pointOfClosedPoint ρ y hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  obtain ⟨e',he'⟩ := hF i hi
  exact elliptic_finite_zero_class_dml π dim ρ w p hp s hs hx hr hy i e' he' hrel
    f hf g hg hc hB hself hfin

end DML.Ramification
