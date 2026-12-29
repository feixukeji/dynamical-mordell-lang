import HorizontalDegree
import BirationalNormal
import LinePairGerms

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem not_ray_of_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {x : space K} (hx : Order.height x = 1) (c : CurveModel (base K) x)
    (hdeg : 1 < degree (c.map.lineMap (hyperplane K))) (l : Line K) : x ∉ l.carrier := by
  classical
  intro hl
  have := Line.integral_source K
  have := l.closed_immersion
  obtain ⟨z,hz⟩ := hl
  have hz' : Order.height z = 1 := by
    rw [← l.incl.height_of_isClosedImmersion, hz, hx]
  have hgen : Order.height (genericPoint (source K)) = 1 := by
    have h := Scheme.dim_eq_height (x := genericPoint (source K))
      (fun w => genericPoint_specializes w)
    exact WithBot.coe_eq_coe.mp (h.symm.trans (Line.source_dim K))
  have hzg : z = genericPoint (source K) := by
    by_contra hn
    have hlt : z < genericPoint (source K) := lt_iff_le_not_ge.mpr
      ⟨genericPoint_specializes z, fun h => hn
        ((show z ⤳ genericPoint (source K) from h).antisymm (genericPoint_specializes z)).eq⟩
    have h := Order.height_strictMono hlt (by rw [hz']; exact ENat.one_lt_top)
    rw [hz',hgen] at h
    exact lt_irrefl _ h
  have hr : range (incl x) = range (⇑l.incl) := by
    have h := (genericPoint_spec (source K)).image l.incl.continuous
    rw [image_univ, l.incl.isClosedMap.isClosed_range.closure_eq,
      ← hzg, hz] at h
    exact (locus_range x).trans h
  obtain ⟨u,hu,he⟩ := presentation_iso hr.symm
  have := hu
  have : AlgebraicGeometry.IsIntegral (locus x) := inferInstance
  let v := c.j ≫ inv u
  have hv : v ≫ l.incl = c.map := by
    dsimp [v]
    rw [← he, Category.assoc, IsIso.inv_hom_id_assoc]
  have hb : Birat v := c.birat.comp (Birat.of_isIso (inv u))
  have := hb.isDominant
  have : IsFinite v := by dsimp [v]; infer_instance
  have : IsIso v := DML.integral_birat_iso (normal_of_smooth (lineBase K)) v hb
  have : IsProjective (lineBase K) := inferInstanceAs
    (IsProjective (ProjectiveLine.π (Sp K)))
  have : IsProjective (c.map ≫ base K) := c.projective
  have hvbase : v ≫ lineBase K = c.map ≫ base K := by
    rw [← l.over, ← Category.assoc, hv]
  have h1 : coverDegree v = 1 := by
    rw [← rank_eq_degree v (genericPoint _), v.finrank_eq_one_of_isIso]
    rfl
  have hh := flat_projection (lineBase K) (Line.source_dim K)
    (c.map ≫ base K) (dim_curve c.smooth) v hvbase (l.incl.lineMap (hyperplane K))
  change degree ((v.lineMap.comp l.incl.lineMap) (hyperplane K)) = _ at hh
  rw [← Scheme.Hom.comp_lineMap, hv, h1, Nat.cast_one, one_mul, l.degree_one] at hh
  omega

end DML.ProjectivePlane
