import DominantMapFromCurve
import NumericFinitePull
import FibreIntersectionDegree

noncomputable section
namespace DML.Numeric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem degree_pull_num_scaled {K : Type} [Field K] [IsAlgClosed K]
    {X C : Scheme.{0}} [AlgebraicGeometry.IsIntegral C]
    (π : X ⟶ Sp K) [IsProjective π] (q : C ⟶ Sp K) [IsProjective q]
    (hC : topologicalKrullDim C = 1) (v : C ⟶ X) (hv : v ≫ π = q)
    {A H : X.Line} (ha : H.IsAmple) {d : ℤ}
    (hn : numClass A = (d:ℝ) • numClass H) :
    degree (v.lineMap A) = d * degree (v.lineMap H) := by
  classical
  by_cases hnc : ∃ x y : C, v x ≠ v y
  · let z := v (genericPoint C)
    have hsub : range (⇑v) ⊆ closure {z} := by
      rintro _ ⟨x,rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map v.continuous)
    obtain ⟨u,hu⟩ := factor_locus v z hsub
    have := IsProjective.of_isClosedImmersion (incl z)
    have : IsProjective (incl z ≫ π) := IsProjective.comp (incl z) π
    have hbase : u ≫ incl z ≫ π = q := by rw [← Category.assoc,hu,hv]
    have hgen : u (genericPoint C) = genericPoint (locus z) := by
      apply (incl z).isEmbedding.injective
      rw [← Scheme.Hom.comp_apply,hu,locus_generic]
    have : IsDominant u := ⟨fun y => (genericPoint_specializes y).mem_closed isClosed_closure
      (subset_closure ⟨genericPoint C,hgen⟩)⟩
    obtain ⟨x,y,hxy⟩ := hnc
    have : Nontrivial (locus z) := ⟨u x,u y,fun h => hxy (by
      rw [← hu,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,h])⟩
    have : IsFinite u := dominant_map_from_curve_finite q hC (incl z ≫ π) u hbase
    have huS : AlgebraicGeometry.Surjective u :=
      surjective_of_isDominant_of_isClosed_range u u.isClosedMap.isClosed_range
    have := IsProjective.isProper (incl z ≫ π)
    have hzdim := (DML.Extension.dim_of_finite_surjective (incl z ≫ π) u huS.1).symm.trans hC
    let t : Test X := ⟨locus z,inferInstance,hzdim,incl z,inferInstance⟩
    have hnum := congrFun (congrArg Subtype.val hn) t
    change (degree ((incl z).lineMap A) : ℝ) =
      (d:ℝ) * (degree ((incl z).lineMap H) : ℝ) at hnum
    have hnum' : degree ((incl z).lineMap A) = d * degree ((incl z).lineMap H) := by
      exact_mod_cast hnum
    obtain ⟨_,hprop⟩ := curve_pull_proportional (incl z ≫ π) hzdim q hC u
      ((incl z).lineMap H) (ha.pull_affine _)
    have h := hprop ((incl z).lineMap A)
    rw [hnum'] at h
    have hz : Order.height z = 1 := by
      have h := Scheme.dim_eq_height (x := genericPoint (locus z)) (fun a => genericPoint_specializes a)
      rw [← (incl z).height_of_isClosedImmersion,locus_generic,hzdim] at h
      exact WithBot.coe_eq_coe.mp h.symm
    have hdpos := weight_pos z π hz ha
    have hdne : degree ((incl z).lineMap H) ≠ 0 := ne_of_gt hdpos
    have he : degree (u.lineMap ((incl z).lineMap A)) =
        d*degree (u.lineMap ((incl z).lineMap H)) := by
      apply mul_right_cancel₀ hdne
      linarith only [h, show degree (u.lineMap ((incl z).lineMap H)) *
        (d * degree ((incl z).lineMap H)) =
          d * degree (u.lineMap ((incl z).lineMap H)) * degree ((incl z).lineMap H) by ring]
    simpa only [← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,hu] using he
  · push Not at hnc
    rw [degree_constant_pull π q hC v hnc A,degree_constant_pull π q hC v hnc H,mul_zero]

end DML.Numeric
