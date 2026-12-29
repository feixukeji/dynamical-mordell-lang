module

public import RationalVertices

/-! Geometric lifts of rational curve vertices in the graph.
An edge is preserved on the algebraic closure, because the original
image is closed and the map is defined over the base. -/
@[expose] public noncomputable section
namespace DML.Graph
open AlgebraicGeometry CategoryTheory Set Function TopologicalSpace Order
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] {K : Type} [Field K]
    (π : X ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim X = 2)

include dim in
theorem vertex_height {x : X} (hx : x ∈ vertices (rational π)) : height x = 1 := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hlt : x < genericPoint X := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes _,fun h => hx.1 ((show x ⤳ genericPoint X from h).antisymm
      (genericPoint_specializes _)).eq⟩
  have h := height_strictMono hlt (π.height_lt_top _)
  rw [generic_height dim] at h
  have h₁ : height x ≤ 1 := le_of_not_gt fun h' =>
    h.not_ge ((ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h')
  apply h₁.antisymm
  apply Order.one_le_iff_ne_zero.mpr
  intro hz
  apply vertex_not_closed _ hx
  apply isClosed_of_closure_subset
  intro y hy
  have hs := specializes_iff_mem_closure.mpr hy
  exact ((show y ⤳ x from height_eq_zero.mp hz hs).antisymm hs).eq

include dim in
theorem generated_vertex_lift [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
     {x : X} (hx : x ∈ vertices (rational π)) :
    ∃ y : geom π, height y = 1 ∧ closure {y} = geomProj π ⁻¹' closure {x} ∧
      ¬ LogGeneral (incl y ≫ geomπ π) ∅ := by
  have := IsProjective.isProper π
  let j := incl x
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.comp j π
  have hi : (rational (j ≫ π)).Infinite := by
    intro h
    apply hx.2
    apply (h.image j).subset
    rintro _ ⟨⟨a,ha,rfl⟩,hax⟩
    have hs : range a.hom ⊆ closure {x} := by
      rintro _ ⟨z,rfl⟩
      rw [Subsingleton.elim z (show Sp K from IsLocalRing.closedPoint K)]
      exact hax
    obtain ⟨b,hb⟩ := factor_locus a.hom x hs
    exact ⟨_,⟨⟨b⟩,by change b ≫ incl x ≫ π = _; rw [← Category.assoc,hb,ha],rfl⟩,
      congrArg (fun u : Sp K ⟶ X => u (IsLocalRing.closedPoint K)) hb⟩
  have hd := locus_dim x (vertex_height π dim hx)
  obtain ⟨_,hn⟩ := generated_non_general (j ≫ π) fg hd hi
  simpa only [j,locus_range] using geometric_layer π j hd hn

include dim in
theorem vertex_lift [NumberField K] {x : X} (hx : x ∈ vertices (rational π)) :
    ∃ y : geom π, height y = 1 ∧ closure {y} = geomProj π ⁻¹' closure {x} ∧
      ¬ LogGeneral (incl y ≫ geomπ π) ∅ := by
  exact generated_vertex_lift π dim
    (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K)) hx

omit [AlgebraicGeometry.IsIntegral X] in
theorem vertex_step (f : X ⟶ X) (hf : f ≫ π = π)
    {x z : geom π} {y w : X} (hx : closure {x} = geomProj π ⁻¹' closure {y})
    (hz : closure {z} = geomProj π ⁻¹' closure {w}) (he : f y = w) :
    Extension.baseMap π f hf (geomBase K) x = z := by
  have := IsProjective.isProper π
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have := IsProper.of_comp f π
  let g := Extension.baseMap π f hf (geomBase K)
  have h : IsGenericPoint y (closure {y}) := rfl
  have hi := h.image f.continuous
  rw [(f.isClosedMap _ isClosed_closure).closure_eq,he] at hi
  have hb := Scheme.image_preimage_eq_of_isPullback (Extension.square π f hf (geomBase K)) (closure {y})
  change g '' (geomProj π ⁻¹' closure {y}) = geomProj π ⁻¹' (f '' closure {y}) at hb
  rw [← hx,← hi.def,← hz] at hb
  have hg := (show IsGenericPoint x (closure {x}) from rfl).image g.continuous
  rw [hb,isClosed_closure.closure_eq] at hg
  exact hg.eq (show IsGenericPoint z (closure {z}) from rfl)

end DML.Graph
