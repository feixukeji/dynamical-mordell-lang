import RelativeNumericalSpan
import PointedRelativePicardCyclic
import PrimeSelfProjection

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Picard

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [Smooth p] [IsProjective p] [GeometricallyIntegral p]
    (hp : p ≫ lineBase K = π)
    (s : source K ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false

variable (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
    ProjectiveLine (Sp (source K).Fn))
    (he : (pullback.lift ((source K).fromSpecStalk (genericPoint (source K)) ≫ s) (𝟙 _)
        (by rw [Category.assoc,hs,Category.comp_id]; exact (Category.id_comp _).symm) :
        Sp (source K).Fn ⟶ (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme)) ≫
      e.hom = ProjectiveLine.center (Sp (source K).Fn) 1)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hc : f ≫ p = p ≫ g) (hg : g ≫ lineBase K = lineBase K)
    (hdeg : 1 < coverDegree f)
    (hpre : (⇑f) ⁻¹' {s (genericPoint (source K))} = {s (genericPoint (source K))})
    (hneg : weight (primeLine (s (genericPoint (source K)))) (s (genericPoint (source K))) < 0)

include dim hp hs he hf hc hg hdeg hpre hneg

theorem negative_section_p1_polarized :
    1 < coverDegree g ∧ ∀ L : X.Line,
      (f.lineMap L).Isomorphic (L^coverDegree g) := by
  have : IsProjective (lineBase K) := inferInstanceAs (IsProjective (ProjectiveLine.π (Sp K)))
  have hρ := Line.source_smooth K
  have := hρ.smooth
  have := IsProjective.isProper π
  have := IsProjective.isProper (lineBase K)
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
  have := IsProjective.isProper p
  have hsur : Function.Surjective (⇑p) := fun y => ⟨s y,by
    rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hsur.denseRange⟩
  let x := s (genericPoint (source K))
  have hx : Order.height x = 1 := by
    rw [show x = s (genericPoint (source K)) from rfl,s.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint (source K))
      (fun z => genericPoint_specializes z)).symm.trans (dim_curve hρ))
  have hr : range (⇑s) = closure {x} := by
    have hh := (genericPoint_spec (source K)).image s.continuous
    rw [image_univ,s.isClosedMap.isClosed_range.closure_eq] at hh
    exact hh.symm
  obtain ⟨a,ha,_,hS,hag⟩ := negative_section_degree π (lineBase K) hρ dim p s hs hp f g hc hg hpre hneg
  have hh := intersection_projection_formula π dim f hf (primeLine x) (primeLine x)
  have hS' : (f.lineMap (primeLine x)).Isomorphic ((primeLine x)^a) := hS
  rw [intersection_iso_left π dim hS',intersection_comm π dim ((primeLine x)^a) _,
    intersection_iso_left π dim hS',← zpow_natCast,intersection_zpow,
    intersection_comm π dim ((primeLine x)^(a:ℤ)) (primeLine x),intersection_zpow,
    intersection_prime π dim hx] at hh
  have heq : (a:ℤ)^2 * weight (primeLine x) x = (coverDegree f : ℤ) * weight (primeLine x) x := by
    rw [pow_two,mul_assoc]
    exact hh
  have hn : weight (primeLine x) x ≠ 0 := hneg.ne
  have ha2 : a^2 = coverDegree f := by exact_mod_cast mul_right_cancel₀ hn heq
  have hag' : 1 < a := by
    by_contra! h
    have h' : a^2 ≤ 1 := by nlinarith
    omega
  refine ⟨hag ▸ hag',fun L => ?_⟩
  have : AlgebraicGeometry.IsIntegral (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) := inferInstance
  obtain ⟨N,m,hL⟩ := relative_picard_of_pointed_p1_cyclic π dim (lineBase K) hρ p hp s hs hx hr e he L
  have hL' := p1_relative_polarization p f g hc hg hag hS' m N hL
  rw [hag]
  exact hL'

end DML.ProjectivePlane
