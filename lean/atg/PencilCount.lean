module

public import ProjectionFibre
public import DirectionCardinality

/-! A fibre of the surface map contains at most d distinct closed
points in any single direction of the pencil. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {p : space K} {hc : IsClosed {p}} {f : space K ⟶ space K} {d : ℕ}
    (B : PencilBase f hc d) (c : NormalizedChain (base K) f)

theorem pencil_count (h : Pencil f p d)
    (x : Fin (d+1) → (punctured hc).toScheme) (hx : Function.Injective x)
    (h0 : IsClosed {x 0}) (he : ∀ i, f ((punctured hc).ι (x i)) = f ((punctured hc).ι (x 0))) :
    ¬ ∀ i, B.map (x i) = B.map (x 0) := by
  intro same
  have := Line.integral_source K
  obtain ⟨l,hl,heq⟩ := projection_fibre B.toProjection _ (projection_closed B.toProjection h0)
  have hy (i) : (punctured hc).ι (x i) ∈ l.carrier := heq.le (same i)
  obtain ⟨m,_,_,g,_,_,ho,eg,deg⟩ := h l hl
  have := m.closed_immersion
  have := l.closed_immersion
  choose z hz using fun i => (show ∃ y, l.incl y = (punctured hc).ι (x i) from hy i)
  have hi : Function.Injective z := by
    intro i j e
    exact hx ((punctured hc).ι.isEmbedding.injective (by rw [← hz,← hz,e]))
  have eq (i) : g (z i) = g (z 0) := by
    apply m.incl.isEmbedding.injective
    simp only [← Scheme.Hom.comp_apply g m.incl,eg,Scheme.Hom.comp_apply,hz,he]
  have hc' : IsClosed {z 0} := by
    have hu : IsClosed {(punctured hc).ι (x 0)} := by
      have := punctured_finite_type hc
      let a := pointOfClosedPoint (puncturedBase hc) (x 0) h0
      have ha : (a ≫ (punctured hc).ι) ≫ base K = 𝟙 _ := by
        rw [Category.assoc]
        exact pointOfClosedPoint_comp ..
      have hm := closed_image_point _ _ ha
      have ht : (⟨a ≫ (punctured hc).ι⟩ : (space K).pt K).support = (punctured hc).ι (x 0) :=
        congrArg (punctured hc).ι (pointOfClosedPoint_apply ..)
      rwa [ht] at hm
    rw [← hz] at hu
    exact IntegralFibers.reflects_closed l.incl _ hu
  have hh := direction_cardinality g ho z hi _ eq (by
    rw [← image_singleton]; exact g.isClosedMap _ hc')
  exact (lt_irrefl d) (deg ▸ hh)

end DML.ProjectivePlane
