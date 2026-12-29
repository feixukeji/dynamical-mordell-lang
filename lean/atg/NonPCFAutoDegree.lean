import PolarizedFibrationDegrees
import NonPCFFibrationDML

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (p : geom π ⟶ source (AlgebraicClosure K)) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (b : source (AlgebraicClosure K) ⟶ source (AlgebraicClosure K)) [IsFinite b] [IsDominant b]
    (ho : p ≫ lineBase (AlgebraicClosure K) = geomπ π)
    (hb : b ≫ lineBase (AlgebraicClosure K) = lineBase (AlgebraicClosure K))
    (hc : Extension.baseMap π f hf (geomBase K) ≫ p = p ≫ b)
    (hn : ¬ LinePCF b)

attribute [local instance] Line.integral_source

include dim ha hd hp ho hb hc

omit [CharZero K] in
theorem geometric_fibration_base_degree : coverDegree b = d := by
  let q := geomπ π
  let j := geomProj π
  let g := Extension.baseMap π f hf (geomBase K)
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have := IsProjective.isProper π
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have hdim := (Extension.dimension π _ j q sq).trans dim
  have hg : g ≫ q = q := Extension.over π f hf _
  have he : g ≫ j = j ≫ f := (Extension.square π f hf (geomBase K)).w.symm
  have : IsFinite g := MorphismProperty.of_isPullback (Extension.square π f hf _) inferInstance
  have : AlgebraicGeometry.Surjective f := surjective_of_isDominant_of_isClosed_range f
    f.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective g := MorphismProperty.of_isPullback
    (Extension.square π f hf _) inferInstance
  have : IsProjective (lineBase (AlgebraicClosure K)) := inferInstanceAs
    (IsProjective (ProjectiveLine.π (Sp (AlgebraicClosure K))))
  exact polarized_fibration_base_degree q hdim (lineBase (AlgebraicClosure K))
    (Line.source_smooth (AlgebraicClosure K)) p ho g hg b hb hc (ha.pull_affine j) hd
    (pull_polarization j he hp)

include hn

theorem nonpcf_fibration_auto_model :
    ChainExclusionModel (AlgebraicClosure K) (geom π) π f := by
  have h := geometric_fibration_base_degree π dim f hf ha hd hp p b ho hb hc
  exact nonpcf_fibration_model π dim f hf ha hd hp p b ho hb hc
    (p1_polarized_of_degree b hb h) hn

variable (fg : (⊤ : IntermediateField ℚ K).FG)
include fg

theorem nonpcf_fibration_auto_algebraic_dml {F : Type} [Field F] [Algebra K F]
    [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) :=
  generated_chain_algebraic_dml fg (algebraic_trdeg K (AlgebraicClosure K)).symm
    π dim f hf (nonpcf_fibration_auto_model π dim f hf ha hd hp p b ho hb hc hn)

theorem nonpcf_fibration_auto_scheme_dml : SchemeDML f :=
  generated_chain_scheme_dml fg (algebraic_trdeg K (AlgebraicClosure K)).symm
    π dim f hf (nonpcf_fibration_auto_model π dim f hf ha hd hp p b ho hb hc hn)

end DML.ProjectivePlane
