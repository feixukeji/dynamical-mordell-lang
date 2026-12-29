import NegativeRuling
import PeriodicLength

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

attribute [local instance] Line.integral_source

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [Smooth p] [IsProjective p] [GeometricallyIntegral p]
    (hp : p ≫ lineBase K = π)
    (s : source K ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : 1 < coverDegree f)
    (hneg : weight (primeLine (s (genericPoint (source K)))) (s (genericPoint (source K))) < 0)

include dim hp hs he hf hdeg hneg

theorem negative_ruling_iterate_polarized :
    ∃ k : ℕ, 0 < k ∧ ∃ (b : source K ⟶ source K), IsFinite b ∧
      IsDominant b ∧ b ≫ lineBase K = lineBase K ∧
      morphismIterate f k ≫ p = p ≫ b ∧
      ∃ d : ℕ, 1 < d ∧ ∃ H : X.Line, H.IsAmple ∧
        ((morphismIterate f k).lineMap H).Isomorphic (H^d) ∧
        (b.lineMap (lineBundle K)).Isomorphic ((lineBundle K)^d) := by
  have : IsProjective (lineBase K) := inferInstanceAs (IsProjective (ProjectiveLine.π (Sp K)))
  have hρ := Line.source_smooth K
  have := hρ.smooth
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let x := s (genericPoint (source K))
  have hx : Order.height x = 1 := by
    rw [show x = s (genericPoint (source K)) from rfl,s.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint (source K))
      (fun z => genericPoint_specializes z)).symm.trans (dim_curve hρ))
  obtain ⟨g,_,_,hg,hc⟩ := negative_ruling_preserved π dim (lineBase K) hρ p hp s hs e he f hf hneg
  obtain ⟨k,hk,hpre,_⟩ := negative_return π dim f hf hdeg (x := x) ⟨hx,hneg⟩
  let F := morphismIterate f k
  let b := morphismIterate g k
  have hF : F ≫ π = π := iterate_over f π hf k
  have hb : b ≫ lineBase K = lineBase K := iterate_over g _ hg k
  have hcomm : F ≫ p = p ≫ b := iterate_compatible p hc k
  have hw := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hw.rdim,hw.rdim])
  have : Flat g := g.flat_of_smooth_lqf (lineBase K) (lineBase K) (fun z => by rw [hρ.rdim,hρ.rdim])
  have := (finite_flat_iterate f k).1
  have := (finite_flat_iterate g k).1
  have := iterate_dominant f k
  have := iterate_dominant g k
  have hdF : 1 < coverDegree F := by
    change 1 < coverDegree (morphismIterate f k)
    rw [degree_iterate f]
    exact one_lt_pow₀ hdeg hk.ne'
  obtain ⟨hd,hpol⟩ := negative_section_p1_polarized_unpointed π dim p hp s hs e he
    F hF b hcomm hb hdF hpre hneg
  obtain ⟨H,hH⟩ := IsProjective.exists_isAmple π
  exact ⟨k,hk,b,inferInstance,inferInstance,hb,hcomm,coverDegree b,hd,H,hH,hpol H,
    p1_polarized_degree b hb⟩

end DML.ProjectivePlane
