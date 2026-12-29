import PCFVerticalPrime
import HorizontalPositive
import FibrationSmallBranch
import NegativeCurvePeriod

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (hneg : weight (primeLine x) x < 0)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] (hc : f ≫ p = p ≫ g)
    (hdeg : 1 < coverDegree f) (hpcf : LinePCF g)

include dim w hp hs hx hr hneg he hf hc hdeg hpcf

theorem pcf_negative_wandering_positive {z : X} (hz : z ∈ primes f)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] z)) :
    0 < weight (primeLine z) z := by
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have hpS : Function.Surjective (⇑p) := fun y => ⟨s y,by rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hpS.denseRange⟩
  have hhorizontal := pcf_wandering_horizontal π dim ρ w p hp f hf g hc hpcf hz hi
  have hne : z ≠ x := by
    intro h
    subst z
    obtain ⟨n,hn,hp',_⟩ := negative_period π dim f hf hdeg (x := x) ⟨hx,hneg⟩
    exact hn.ne' (hi (show (⇑f)^[n] x = (⇑f)^[0] x from hp'))
  have : AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) := inferInstance
  obtain ⟨N,m,hL⟩ := DML.Picard.relative_picard_of_p1 π dim ρ w p hp s hs hx hr e he (primeLine z)
  exact horizontal_distinct_positive π ρ w p hp dim s hs hx hr hneg hz.1 hhorizontal hne hL

variable {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H^d))
    (hn : exceptionalPoints g = ∅)

include ha hd hpol hn

theorem pcf_negative_ruling_branch (bad : ¬ FieldDML π f hf) : SmallBranch f d := by
  have := IsProjective.isProper p
  apply fibration_positive_branch π dim f hf ha hd hpol p g hc
    (fun y _ => inferInstance) (fun y _ => fibre_dimension π dim ρ w p hp y) hn bad
  intro z hz hfull
  have hi := wandering π dim f z hz.1 hfull
  exact pcf_negative_wandering_positive π dim ρ w p hp s hs hx hr hneg e he f hf g hc hdeg hpcf hz hi

end DML.Ramification
