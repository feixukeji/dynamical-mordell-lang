import NegativeSectionP1
import RelativeNumericTwist
import NumericPullbackScaling

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard DML.Numeric

set_option backward.isDefEq.respectTransparency false in
theorem negative_section_numeric_twist {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] [IsDominant g]
    (hc : f ≫ p = p ≫ g) (hg : g ≫ ρ = ρ)
    (hdeg : 1 < coverDegree f)
    (hpre : (⇑f) ⁻¹' {s (genericPoint B)} = {s (genericPoint B)})
    (hneg : weight (primeLine (s (genericPoint B))) (s (genericPoint B)) < 0) :
    ∃ d : ℕ, 1 < d ∧ coverDegree f = d^2 ∧ coverDegree g = d ∧ ∀ L : X.Line,
      ∃ N : B.Line, degree N = 0 ∧ (f.lineMap L).Isomorphic (L^d * p.lineMap N) := by
  classical
  have := IsProjective.isProper ρ
  have := w.smooth
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have := IsProjective.isProper p
  have hsur : Function.Surjective (⇑p) := fun y => ⟨s y,by
    rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hsur.denseRange⟩
  let x := s (genericPoint B)
  have hx : Order.height x = 1 := by
    rw [show x = s (genericPoint B) from rfl,s.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint B)
      (fun z => genericPoint_specializes z)).symm.trans (dim_curve w))
  have hr : range (⇑s) = closure {x} := by
    have hh := (genericPoint_spec B).image s.continuous
    rw [image_univ,s.isClosedMap.isClosed_range.closure_eq] at hh
    exact hh.symm
  obtain ⟨a,ha,_,hS,hag⟩ := negative_section_degree π ρ w dim p s hs hp f g hc hg hpre hneg
  have hh := intersection_projection_formula π dim f hf (primeLine x) (primeLine x)
  have hS' : (f.lineMap (primeLine x)).Isomorphic ((primeLine x)^a) := hS
  rw [intersection_iso_left π dim hS',intersection_comm π dim ((primeLine x)^a) _,
    intersection_iso_left π dim hS',← zpow_natCast,intersection_zpow,
    intersection_comm π dim ((primeLine x)^(a:ℤ)) (primeLine x),intersection_zpow,
    intersection_prime π dim hx] at hh
  have heq : (a:ℤ)^2 * weight (primeLine x) x = (coverDegree f : ℤ) * weight (primeLine x) x := by
    rw [pow_two,mul_assoc]; exact hh
  have ha2 : a^2 = coverDegree f := by exact_mod_cast mul_right_cancel₀ hneg.ne heq
  have hag' : 1 < a := by
    by_contra! h
    have h' : a^2 ≤ 1 := by nlinarith
    omega
  refine ⟨a,hag',ha2.symm,hag,fun L => ?_⟩
  have : AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) := inferInstance
  obtain ⟨N,m,hL⟩ := relative_picard_of_p1 π dim ρ w p hp s hs hx hr e he L
  exact relative_scaling_twist ρ w p f g hc hg hag hS' m N hL

end DML.Ramification
