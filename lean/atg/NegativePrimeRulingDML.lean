import NegativeSectionUnique
import NegativeRulingNumericField
import NegativeSectionP1
import NegativeRuling

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
theorem negative_prime_ruling_algebraic_dml {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : 1 < coverDegree f)
    (ρ : B ⟶ Sp (AlgebraicClosure K)) [IsProjective ρ] (w : SmoothN ρ 1)
    (hcan : 0 ≤ degree (canonical ρ))
    (p : geom π ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (ho : p ≫ ρ = geomπ π)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    {z : geom π} (hz : z ∈ NegativePrime (geom π))
    {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K L))) := by
  let q := geomπ π
  have sq : IsPullback (geomProj π) q π (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : Smooth q := MorphismProperty.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hd := (Extension.dimension π _ _ _ sq).trans dim
  obtain ⟨s,_,hs,hsz⟩ := negative_prime_is_section q hd ρ w p ho e he hz.1 hz.2
  exact generated_negative_ruling_numeric_algebraic_dml fg π dim f hf hdeg
    ρ w hcan p ho s hs e he (hsz.symm ▸ hz.2)

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
theorem negative_prime_p1_polarized {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ lineBase K = π)
    (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : 1 < coverDegree f) {z : X} (hz : z ∈ NegativePrime X) :
    ∃ (b : source K ⟶ source K) (_ : IsDominant b), IsFinite b ∧
      b ≫ lineBase K = lineBase K ∧ f ≫ p = p ≫ b ∧
      ∃ d : ℕ, 1 < d ∧ coverDegree b = d ∧
        (∀ L : X.Line, (f.lineMap L).Isomorphic (L^d)) := by
  have : IsProjective (lineBase K) := inferInstance
  let w := Line.source_smooth K
  obtain ⟨s,_,hs,hsz⟩ := negative_prime_is_section π dim (lineBase K) w p hp e he hz.1 hz.2
  have hneg : weight (primeLine (s (genericPoint (source K)))) (s (genericPoint (source K))) < 0 :=
    hsz.symm ▸ hz.2
  obtain ⟨b,_,_,hb,hc⟩ := negative_ruling_preserved π dim (lineBase K) w p hp s hs e he f hf hneg
  have hpre := (negative_prime_total_invariant_on_ruling π dim (lineBase K) w p hp e he f hf hz).2
  obtain ⟨hd,hpol⟩ := negative_section_p1_polarized_unpointed π dim p hp s hs e he f hf b hc hb hdeg
    (by rw [hsz]; exact hpre) hneg
  exact ⟨b,inferInstance,inferInstance,hb,hc,coverDegree b,hd,rfl,hpol⟩

end DML.Ramification
