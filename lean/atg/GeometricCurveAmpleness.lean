import CurveGeneratedDegree
import OAI.NumberTheory.Vojta.Geometry.LineBundle.BaseChange

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π]

theorem globallyGenerated_of_geom {L : X.Line}
    (h : ((geomProj π).lineMap L).GloballyGenerated) :
    L.GloballyGenerated := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have sq : IsPullback (geomProj π) (geomπ π) π (geomBase K) := .of_hasPullback ..
  have : AlgebraicGeometry.Surjective (geomProj π) := MorphismProperty.of_isPullback sq.flip inferInstance
  have hf : (algebraMap K (AlgebraicClosure K)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  intro x
  obtain ⟨y,rfl⟩ := (geomProj π).surjective x
  obtain ⟨t,ht,hu⟩ := h y
  exact exists_unit_flat sq hf L ht y hu

variable [CharZero K] [GeometricallyIntegral π] [Smooth π] (w : SmoothN π 1)

include w

theorem positive_geometric_curve_ample {L : X.Line}
    (h : 0 < degree ((geomProj π).lineMap L)) : L.IsAmple := by
  let q := geomπ π
  let j := geomProj π
  have sq : IsPullback j q π (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have w' : SmoothN q 1 := ⟨inferInstance,fun z =>
    (Scheme.Hom.rdim_baseChange sq z).trans (w.rdim _)⟩
  have := IsProjective.isProper π
  obtain ⟨A,ha⟩ := IsProjective.exists_isAmple π
  obtain ⟨b,hb⟩ := large_degree_generated q w'
  have h' : 0 < degree (j.lineMap L) := h
  let n := (b + degree (j.lineMap A)).natAbs + 1
  have hgg : (L^n / A).GloballyGenerated := by
    apply globallyGenerated_of_geom π
    apply hb
    change b < degree (j.lineMap (L^n / A))
    rw [map_div,map_pow,degree_div q (dim_curve w'),DML.Numeric.power_degree q (dim_curve w')]
    have hn : b + degree (j.lineMap A) < (n:ℤ) := by unfold n; omega
    exact (lt_sub_iff_add_lt.mpr (hn.trans_le (le_mul_of_one_le_right
      (Int.natCast_nonneg _) (by omega))))
  have he := ha.mul_globallyGenerated hgg
  rw [mul_comm,div_mul_cancel] at he
  exact (isAmple_pow_iff (by unfold n; omega : 0 < n)).mp he

end DML.Ramification
