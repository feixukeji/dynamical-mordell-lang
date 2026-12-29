import RelativeTwistClass
import ThreeSectionsMap
import FibrationSmallBranchNumeric
import PCFNegativeBranch
import AmpleGapDML
import CanonicalCurveEtale
import CurveP1EtaleModel

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
theorem generated_negative_numeric_geometric_dml {K : Type} [Field K] [CharZero K]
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
    (hneg : weight (primeLine (s (genericPoint B))) (s (genericPoint B)) < 0)
    (b : B ⟶ B) [IsFinite b] [IsDominant b] (hb : b ≫ ρ = ρ)
    (hc : Extension.baseMap π f hf (geomBase K) ≫ p = p ≫ b)
    (hpre : (⇑(Extension.baseMap π f hf (geomBase K))) ⁻¹' {s (genericPoint B)} =
      {s (genericPoint B)}) :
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
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have hdim := (Extension.dimension π _ j q sq).trans dim
  have hG : G ≫ q = q := Extension.over ..
  have hcomm : G ≫ j = j ≫ f := (Extension.square π f hf _).w.symm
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
  obtain ⟨d,hd,hr,hdb,htwist⟩ :=
    negative_section_numeric_twist q hdim ρ w p ho s hs e he G hG b hc hb hdG hpre hneg
  have hpcf := nonnegative_canonical_curve_pcf ρ w b hb hcan
  have hn := nonnegative_canonical_no_exceptional ρ w b hb hcan (hdb ▸ hd)
  obtain ⟨H,ha⟩ := IsProjective.exists_isAmple π
  have ha' := ha.pull_affine j
  have hnum := relative_twist_numClass q ρ w p G htwist ha'
  have hgap' := relative_ample_gap ρ w p G b hc hb hd hdb htwist ha'
  have hgap : ((f.lineMap H)^2 / H^3).IsAmple := by
    apply ample_of_geom π
    have heq : j.lineMap (f.lineMap H) = G.lineMap (j.lineMap H) := by
      change (j.lineMap.comp f.lineMap) H = _
      rw [← Scheme.Hom.comp_lineMap,← hcomm,Scheme.Hom.comp_lineMap]
      rfl
    rw [map_div,map_pow,map_pow,heq]
    exact hgap'
  let x := s (genericPoint B)
  obtain ⟨hx,hsr⟩ := section_prime_data ρ w s
  have := IsProjective.isProper p
  by_contra bad
  have bad' : ¬ FieldDML q G hG := fun h => bad (FieldDML.to_scheme q G hG h)
  have hpos (z : geom π) (hz : z ∈ primes G) (hfull : hull G (G z) = univ) :
      0 < weight (primeLine z) z :=
    pcf_negative_wandering_positive q hdim ρ w p ho s hs hx hsr hneg e he G hG b hc hdG hpcf hz
      (wandering q hdim G z hz.1 hfull)
  have hsml := fibration_positive_branch_numeric q hdim G hG ha' hd hnum hr.le
    p b hc (fun y _ => inferInstance) (fun y _ => fibre_dimension q hdim ρ w p ho y) hn bad' hpos
  have hmodel : AmpleGapExclusionModel (AlgebraicClosure K) (geom π) π f :=
    ⟨inferInstance,H,2,3,ha,by decide,hgap,q,j,algebraMap K _,G,sq,hcomm,hG,
      small_branch_no_chain_numeric q hdim G hG ha' hd hnum hsml⟩
  exact bad (DML.ample_gap_algebraic_dml fg (algebraic_trdeg K (AlgebraicClosure K)).symm
    π dim f hf hmodel)

end DML.Ramification
