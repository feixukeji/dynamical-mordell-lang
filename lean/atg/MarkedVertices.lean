module

public import LayerVertices
public import BoundaryTransport

/-! Enlarge the original field only after applying the integral
point estimate with the prescribed global boundary. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical Graph Ramification

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] (c : Candidate K)
    (j : c.X ⟶ X) [IsOpenImmersion j] (hj : j ≫ π = c.π)
variable (fg : (⊤ : IntermediateField ℚ K).FG)
    (hsec : HasSectionAt c.π c.x) {D : Set X} (hr : range j = Dᶜ)

include hj fg hsec hr

omit [AlgebraicGeometry.IsIntegral X] in
theorem compactified_vertex (i : ℕ) :
    ∃ y : geom π, height y = 1 ∧ closure {y} = geomProj π ⁻¹' closure {c.compactPoint j i} ∧
      y ∉ (⇑(geomProj π) ⁻¹' D) ∧
      ¬ LogGeneral (incl y ≫ geomπ π) ((⇑(incl y)) ⁻¹' ((⇑(geomProj π)) ⁻¹' D)) := by
  obtain ⟨u,z,hz⟩ := hsec
  let t : ArithmeticCandidate := ⟨K,fg,c,u,z,hz⟩
  obtain ⟨Y,a,ha,he,hg,hd,hn⟩ := t.layer_compactification i π j hj
  have := IsProjective.of_isClosedImmersion a
  have := IsProjective.comp a π
  have := IsProjective.isProper (a ≫ π)
  have := IsProjective.isProper π
  rw [hr,compl_compl] at hn
  obtain ⟨y,hy,hcl,hlog⟩ := geometric_boundary π a hd D hn
  have e : closure {y} = geomProj π ⁻¹' closure {c.compactPoint j i} := by
    rw [hcl,he,c.compactPoint_closure]
  refine ⟨y,hy,e,?_,hlog⟩
  intro hmem
  have hh : IsClosed D := by rw [← compl_compl D,← hr]; exact j.isOpenMap.isOpen_range.isClosed_compl
  have hs := closure_minimal (singleton_subset_iff.mpr hmem)
    (hh.preimage (geomProj π).continuous)
  rw [e] at hs
  obtain ⟨w,hw⟩ := (geomProj π).surjective (c.compactPoint j i)
  have hw' : geomProj π w ∈ D := hs (show geomProj π w ∈ closure {c.compactPoint j i} from
    hw.symm ▸ subset_closure (mem_singleton _))
  have hoff : c.compactPoint j i ∈ Dᶜ := hr.le (mem_range_self _)
  exact hoff (hw ▸ hw')

theorem compactified_chain (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π) (he : c.f ≫ j = j ≫ f)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d)) :
    ∃ w : ℕ → geom π, (∀ i, height (w i) = 1) ∧ Function.Injective w ∧
      (∀ i, Extension.baseMap π f hf (geomBase K) (w (i+1)) = w i) ∧
      (∀ i, w i ∉ (⇑(geomProj π) ⁻¹' D)) ∧
      (∀ i, ¬ LogGeneral (incl (w i) ≫ geomπ π)
        ((⇑(incl (w i))) ⁻¹' ((⇑(geomProj π)) ⁻¹' D))) ∧
      Tendsto (fun i => weight ((geomProj π).lineMap H) (w i)) atTop atTop := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  let a := c.compactPoint j
  have inj := c.compactPoint_injective j
  have step := c.compactPoint_step j f he
  have hva := Candidate.compactPoint_vertex π c j hj hsec
  choose w hw hcl hoff hlog using compactified_vertex π c j hj fg hsec hr
  have hinj : Function.Injective w := by
    intro i l e
    apply inj
    have ee := (geomProj π).surjective.preimage_injective
      ((hcl i).symm.trans ((congrArg (fun z => closure {z}) e).trans (hcl l)))
    exact (show IsGenericPoint (a i) (closure {a l}) from ee).eq
      (show IsGenericPoint (a l) (closure {a l}) from rfl)
  have hstep (i) := vertex_step π f hf (hcl (i+1)) (hcl i) (step i)
  refine ⟨w,hw,hinj,hstep,hoff,hlog,?_⟩
  have eq (i : ℕ) : (⇑f)^[i] (a i) = a 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply,show f (a (i+1)) = a i from step i,ih]
  apply tendsto_atTop.mpr
  intro B
  have small := generated_curves π fg dim f hf ha hd hp _ (hva 0) B.toNat
  filter_upwards [avoids_finite inj small] with l hl
  by_contra! hh
  exact hl ⟨⟨hva l,l,eq l⟩,w l,hw l,hcl l,hh.le.trans (by omega)⟩

end DML
