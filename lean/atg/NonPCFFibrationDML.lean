import P1VerticalCut
import ChainExclusionDML
import P1Polarization

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {f : X ⟶ X} [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {b : source K ⟶ source K} (p : X ⟶ source K) [Smooth p] [GeometricallyIntegral p]
    (ho : p ≫ lineBase K = π) (hb : b ≫ lineBase K = lineBase K)
    (hc : f ≫ p = p ≫ b) {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hpolar : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))

include dim hf ho hb hc ha hd hp hpolar

theorem nonpcf_fibration_no_chain (hn : ¬ LinePCF b) :
    ¬ GrowingPrimeChain π f H := by
  classical
  rintro ⟨y,hy,hi,hs,hl,hg⟩
  let e (i : ℕ) := (CurveModel.exists_model π (y i) (hy i)).some
  choose u hfin hdom hcomm using fun i => (e (i+1)).next (e i) f (hs i)
  let c : NormalizedChain π f := ⟨y,hy,hi,e,u,hcomm⟩
  exact p1_fibration_exclude π dim hf p ho hb hc ha hd hp hpolar c hn
    (fun i => (e i).low (hl i)) hg

end DML.ProjectivePlane

namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (p : geom π ⟶ source (AlgebraicClosure K)) [Smooth p] [GeometricallyIntegral p]
    (b : source (AlgebraicClosure K) ⟶ source (AlgebraicClosure K))
    (ho : p ≫ lineBase (AlgebraicClosure K) = geomπ π)
    (hb : b ≫ lineBase (AlgebraicClosure K) = lineBase (AlgebraicClosure K))
    (hc : Extension.baseMap π f hf (geomBase K) ≫ p = p ≫ b)
    (hpolar : (b.lineMap (lineBundle (AlgebraicClosure K))).Isomorphic
      (lineBundle (AlgebraicClosure K) ^ d)) (hn : ¬ LinePCF b)

include dim hf ha hd hp ho hb hc hpolar hn

theorem nonpcf_fibration_model : ChainExclusionModel (AlgebraicClosure K) (geom π) π f := by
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
  have hn' := nonpcf_fibration_no_chain q hdim hg p ho hb hc (ha.pull_affine j) hd
    (pull_polarization j he hp) hpolar hn
  exact ⟨inferInstance,H,d,ha,hd,hp,q,j,algebraMap K _,g,sq,he,hg,hn'⟩

variable (fg : (⊤ : IntermediateField ℚ K).FG)
include fg

theorem nonpcf_fibration_scheme_dml : SchemeDML f :=
  generated_chain_scheme_dml fg (algebraic_trdeg K (AlgebraicClosure K)).symm
    π dim f hf (nonpcf_fibration_model π dim f hf ha hd hp p b ho hb hc hpolar hn)

theorem nonpcf_fibration_algebraic_dml {F : Type} [Field F] [Algebra K F]
    [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) :=
  generated_chain_algebraic_dml fg (algebraic_trdeg K (AlgebraicClosure K)).symm
    π dim f hf (nonpcf_fibration_model π dim f hf ha hd hp p b ho hb hc hpolar hn)

attribute [local instance] Line.integral_source

omit hpolar in
theorem nonpcf_fibration_degree_algebraic_dml [IsFinite b] [IsDominant b]
    (hdeg : coverDegree b = d) {F : Type} [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] :
    SchemeDML (Extension.baseMap π f hf (Sp.map (algebraMap K F))) :=
  nonpcf_fibration_algebraic_dml π dim f hf ha hd hp p b ho hb hc
    (p1_polarized_of_degree b hb hdeg) hn fg

end DML.ProjectivePlane
