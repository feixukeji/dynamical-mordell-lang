module

public import PencilBase
public import PrimeChainExclusion

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Order Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

theorem weight_on_line {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (l : Line K) (x : space K) (hx : Order.height x = 1) (hl : x ∈ l.carrier) :
    weight (hyperplane K) x = 1 := by
  have := l.closed_immersion
  have := Line.integral_source K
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
  obtain ⟨u,hu,he⟩ := presentation_iso hr
  let _ := hu
  have : IsProjective (lineBase K) := inferInstanceAs
    (IsProjective (ProjectiveLine.π (Sp K)))
  let q := u ≫ lineBase K
  have : IsProjective q := inferInstance
  have hdeg := flat_projection (lineBase K) (Line.source_dim K) q (locus_dim x hx) u rfl
    (l.incl.lineMap (hyperplane K))
  have h1 : coverDegree u = 1 := by
    rw [← rank_eq_degree u (genericPoint _), u.finrank_eq_one_of_isIso]
    rfl
  rw [h1,Nat.cast_one,one_mul,l.degree_one] at hdeg
  unfold weight
  rw [← he, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  exact hdeg

theorem eventually_outside_lines {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} (c : NormalizedChain (base K) f)
    (hg : Tendsto (fun i => weight (hyperplane K) (c.x i)) atTop atTop) :
    ∀ᶠ i in atTop, ∀ l : Line K, c.x i ∉ l.carrier := by
  filter_upwards [hg.eventually (eventually_gt_atTop (1 : ℤ))] with i hi l hl
  have he := weight_on_line l (c.x i) (c.prime i) hl
  omega

end DML.ProjectivePlane
