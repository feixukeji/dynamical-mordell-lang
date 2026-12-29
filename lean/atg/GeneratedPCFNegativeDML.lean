import PCFNegativeBranch
import GeneratedFibrationDML
import IntersectionProjection

noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.ProjectivePlane

variable {K : Type} [Field K] [CharZero K] {X B : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d)) (fg : (⊤ : IntermediateField ℚ K).FG)
    [AlgebraicGeometry.IsIntegral B]
    (ρ : B ⟶ Sp (AlgebraicClosure K)) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : geom π ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (ho : p ≫ ρ = geomπ π)
    (s : B ⟶ geom π) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅ ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hneg : weight (primeLine (s (genericPoint B))) (s (genericPoint B)) < 0)
    (b : B ⟶ B) [IsFinite b]
    (hc : Extension.baseMap π f hf (geomBase K) ≫ p = p ≫ b)
    (hpcf : LinePCF b) (hn : exceptionalPoints b = ∅)

include dim ha hd hp fg w ho hs he hneg hc hpcf hn

theorem generated_pcf_negative_geometric_dml :
    SchemeDML (Extension.baseMap π f hf (geomBase K)) := by
  let q := geomπ π
  let g := Extension.baseMap π f hf (geomBase K)
  let j := geomProj π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have := IsProjective.isProper π
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper q
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip (inferInstance : IsAffineHom (geomBase K))
  have hdim := (Extension.dimension π _ j q sq).trans dim
  have hg : g ≫ q = q := Extension.over ..
  have hcomm : g ≫ j = j ≫ f := (Extension.square π f hf _).w.symm
  have hp' := pull_polarization j hcomm hp
  have : IsFinite g := MorphismProperty.of_isPullback (Extension.square π f hf _) inferInstance
  have : AlgebraicGeometry.Surjective f := surjective_of_isDominant_of_isClosed_range f
    f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback
    (Extension.square π f hf _) inferInstance
  have hdg : 1 < coverDegree g := by
    rw [polarized_degree_exact q hdim g hg (ha.pull_affine j) hp']
    nlinarith
  let x := s (genericPoint B)
  have hx : Order.height x = 1 := by
    rw [show x = s (genericPoint B) from rfl,s.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp ((Scheme.dim_eq_height (x := genericPoint B)
      (fun z => genericPoint_specializes z)).symm.trans (dim_curve w))
  have hr : range (⇑s) = closure {x} := by
    have heq := (genericPoint_spec B).image s.continuous
    rw [image_univ,s.isClosedMap.isClosed_range.closure_eq] at heq
    exact heq.symm
  have := IsProjective.isProper p
  apply generated_fibration_geometric_dml π dim f hf ha hd hp fg p b hc
    (fun y _ => inferInstance) (fun y _ => fibre_dimension q hdim ρ w p ho y) hn
  intro z hz hfull
  have hi := wandering q hdim g z hz.1 hfull
  exact pcf_negative_wandering_positive q hdim ρ w p ho s hs hx hr hneg e he g hg b hc hdg hpcf hz hi

theorem generated_pcf_negative_scheme_dml : SchemeDML f :=
  Extension.scheme_down π f hf _ (generated_pcf_negative_geometric_dml π dim f hf ha hd hp fg
    ρ w p ho s hs e he hneg b hc hpcf hn)

theorem generated_pcf_negative_algebraic_dml {F : Type} [Field F] [Algebra K F]
    [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) :=
  Extension.from_closure π f hf (generated_pcf_negative_geometric_dml π dim f hf ha hd hp fg
    ρ w p ho s hs e he hneg b hc hpcf hn)

end DML
