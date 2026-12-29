import CurveMapCanonical
import FibrationExceptions
import DirectionCritical

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]
    (π : C ⟶ Sp K) [IsProjective π] (w : SmoothN π 1)
    (f : C ⟶ C) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)

theorem finite_cover_degree_pos {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (g : X ⟶ Y) [IsFinite g] [IsDominant g] : 0 < coverDegree g := by
  let _ := g.mapFn.toAlgebra
  have hs := generic_square g
  have : IsFinite (Sp.map g.mapFn) := MorphismProperty.of_isPullback hs inferInstance
  have : Module.Finite Y.Fn X.Fn := (IsFinite.SpecMap_iff _).mp
    (inferInstance : IsFinite (Sp.map g.mapFn))
  exact Module.finrank_pos

include w hf

set_option backward.isDefEq.respectTransparency false in
theorem nonnegative_canonical_curve_etale (h : 0 ≤ degree (canonical π)) :
    Etale f := by
  have := w.smooth
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [w.rdim,w.rdim])
  have hdim := dim_curve w
  have hd := finite_cover_degree_pos f
  let J := w.jacobian w hf
  have hreg : (canonical π / f.lineMap (canonical π)).Reg J := w.reg_jacobian w hf
  have hn : J ≠ 0 := fun e => jacobian_ne_zero w w f hf (genericPoint C) (congrFun e _)
  have he := degree_eq_zeros π hdim hreg hn
  rw [degree_div π hdim,flat_projection π hdim π hdim f hf] at he
  have hz : zeros J = 0 := by
    have hh : 0 ≤ (zeros J:ℤ) := Int.natCast_nonneg _
    have hd' : (1:ℤ) ≤ (coverDegree f : ℤ) := by exact_mod_cast hd
    nlinarith
  have hF := finiteZeros π hdim.le hreg hn
  apply Scheme.Hom.etale_iff_forall_etaleAt.mpr
  intro z
  apply DML.etale_of_jacobian π w f hf z
  by_contra hzu
  have hzpos := hF.pos z hzu
  exact hzpos.not_ge hz.le

theorem nonnegative_canonical_curve_pcf (h : 0 ≤ degree (canonical π)) : LinePCF f := by
  have := nonnegative_canonical_curve_etale π w f hf h
  have hcrit : {z : C | ¬ f.EtaleAt z} = ∅ := by
    ext z
    simp [f.etaleAt z]
  unfold LinePCF linePostcritical
  rw [hcrit]
  simp

theorem nonnegative_canonical_no_exceptional (h : 0 ≤ degree (canonical π))
    (hd : 1 < coverDegree f) : exceptionalPoints f = ∅ := by
  have := nonnegative_canonical_curve_etale π w f hf h
  exact etale_curve_no_exceptional π f hf hd

end DML.Ramification
