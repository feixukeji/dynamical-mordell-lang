import GeneratedNegativeNumericDML
import NegativeRuling
import NegativeCurvePeriod
import PlanePower

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem generated_negative_ruling_geometric_dml {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hdeg : 1 < coverDegree f)
    (ρ : B ⟶ Sp (AlgebraicClosure K)) [IsProjective ρ] (w : SmoothN ρ 1)
    (hcan : 0 ≤ degree (canonical ρ))
    (p : geom π ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (ho : p ≫ ρ = geomπ π)
    (s : B ⟶ geom π) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hneg : weight (primeLine (s (genericPoint B))) (s (genericPoint B)) < 0) :
    SchemeDML (Extension.baseMap π f hf (geomBase K)) := by
  classical
  let q := geomπ π
  let G := Extension.baseMap π f hf (geomBase K)
  let j := geomProj π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have := IsProjective.isProper π
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have hdim := (Extension.dimension π _ j q sq).trans dim
  have hG : G ≫ q = q := Extension.over ..
  have : IsFinite G := MorphismProperty.of_isPullback (Extension.square π f hf _) inferInstance
  have : AlgebraicGeometry.Surjective f := surjective_of_isDominant_of_isClosed_range f
    f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective G := MorphismProperty.of_isPullback
    (Extension.square π f hf _) inferInstance
  have : IsDominant G := ⟨G.surjective.denseRange⟩
  have hw := rank_two π dim
  have hw' := rank_two q hdim
  have : Flat f := f.flat_of_smooth_lqf π π (fun _ => by rw [hw.rdim,hw.rdim])
  have : Flat G := G.flat_of_smooth_lqf q q (fun _ => by rw [hw'.rdim,hw'.rdim])
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation G := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hdG : 1 < coverDegree G := by
    rw [← rank_eq_degree G (genericPoint _),
      Scheme.Hom.finrank_of_isPullback _ _ _ _ (Extension.square π f hf _),rank_eq_degree]
    exact hdeg
  obtain ⟨hx,_⟩ := section_prime_data ρ w s
  obtain ⟨b,_,_,hb,hc⟩ := negative_ruling_preserved q hdim ρ w p ho s hs e he G hG hneg
  obtain ⟨k,hk,hpre,_⟩ := negative_return q hdim G hG hdG ⟨hx,hneg⟩
  let F := morphismIterate f k
  let b' := morphismIterate b k
  have hF := iterate_over f π hf k
  have hb' := iterate_over b ρ hb k
  have := w.smooth
  have : Flat b := b.flat_of_smooth_lqf ρ ρ (fun _ => by rw [w.rdim,w.rdim])
  have := (finite_flat_iterate f k).1
  have := (finite_flat_iterate b k).1
  have := iterate_dominant f k
  have := iterate_dominant b k
  have hdF : 1 < coverDegree F := by
    change 1 < coverDegree (morphismIterate f k)
    rw [degree_iterate f]
    exact one_lt_pow₀ hdeg hk.ne'
  have hcomm : Extension.baseMap π F hF (geomBase K) ≫ p = p ≫ b' := by
    rw [baseMap_iterate π f hf (geomBase K) k]
    exact iterate_compatible p hc k
  have hpre' : (⇑(Extension.baseMap π F hF (geomBase K))) ⁻¹' {s (genericPoint B)} =
      {s (genericPoint B)} := by
    rw [baseMap_iterate π f hf (geomBase K) k]
    exact hpre
  have done := generated_negative_numeric_geometric_dml fg π dim F hF hdF ρ w hcan
    p ho s hs e he hneg b' hb' hcomm hpre'
  rw [baseMap_iterate π f hf (geomBase K) k] at done
  by_contra hbad
  exact failure_power G hbad hk done

end DML.Ramification
