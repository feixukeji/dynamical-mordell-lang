module

public import ProjectionFibre
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Order Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} {hc : IsClosed {p}}

omit [IsAlgClosed K] [CharZero K] in
theorem punctured_smoothN (hc : IsClosed {p}) : SmoothN (puncturedBase hc) 2 := by
  have : Smooth (base K) := inferInstanceAs (Smooth (prod.fst : space K ⟶ Sp K))
  have : Etale (punctured hc).ι := inferInstance
  have : Smooth (punctured hc).ι := inferInstance
  refine ⟨inferInstanceAs (Smooth ((punctured hc).ι ≫ base K)), fun x => ?_⟩
  change ((punctured hc).ι ≫ base K).rdim x = 2
  rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale]
  change 0 + (prod.fst : space K ⟶ Sp K).rdim _ = 2
  rw [PSpace.rdim_fst]
  simp

theorem punctured_integral (hc : IsClosed {p}) :
    AlgebraicGeometry.IsIntegral (punctured hc).toScheme := by
  have := integral K
  have : Nonempty (punctured hc).toScheme := by
    obtain ⟨l,hl⟩ := exists_line_avoiding p
    let z := genericPoint (source K)
    exact ⟨⟨l.incl z, fun h => hl (h ▸ ⟨z,rfl⟩)⟩⟩
  exact isIntegral_of_isOpenImmersion (punctured hc).ι

theorem vertical_fibre (ρ : Projection hc) (x : (punctured hc).toScheme)
    (hx : Order.height ((punctured hc).ι x) = 1) (hy : IsClosed {ρ.map x}) :
    Order.height x = 1 ∧ closure {x} = (⇑ρ.map) ⁻¹' {ρ.map x} := by
  have := IsProjective.isProper (base K)
  have : LocallyOfFiniteType (base K) := inferInstance
  have hxx : Order.height x = 1 := by
    rw [← (base K).height_eq_of_isOpenImmersion (punctured hc).ι x]
    exact hx
  obtain ⟨l,hl,he⟩ := projection_fibre ρ (ρ.map x) hy
  have hlx : (punctured hc).ι x ∈ l.carrier := by
    have h := (Set.ext_iff.mp he x).mp (show x ∈ (⇑ρ.map) ⁻¹' {ρ.map x} from rfl)
    exact h
  obtain ⟨z,hz⟩ := hlx
  have := l.closed_immersion
  have := Line.integral_source K
  have hz' : Order.height z = 1 := by rw [← l.incl.height_of_isClosedImmersion, hz, hx]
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
    rw [hz', hgen] at h
    exact lt_irrefl _ h
  have hr : closure {((punctured hc).ι x)} = l.carrier := by
    have h := (genericPoint_spec (source K)).image l.incl.continuous
    rw [Set.image_univ, l.incl.isClosedMap.isClosed_range.closure_eq, ← hzg, hz] at h
    exact h
  refine ⟨hxx, ?_⟩
  rw [he, (punctured hc).ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton, hr]

end DML.ProjectivePlane
