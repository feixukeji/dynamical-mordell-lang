module

public import PlaneGeometry
public import PlaneChart

/-! Picard generation and geometric numerical rank for the relative plane.
The open with coordinate i nonzero is factorial and its complement is
one prime. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Picard

variable (K : Type) [Field K]

theorem cyclic : Picard.Cyclic (space K) := by
  have := integral K
  have := planeChart_nonempty K 0
  have := planeChart_ufd K 0
  obtain ⟨x,hx,he⟩ := planeChart_boundary K 0
  refine ⟨Ramification.primeLine x,excision (base K) (surface K) hx
    (planeChart_affine K 0) ?_⟩
  rw [he,compl_compl]

theorem multiplier (f : space K ⟶ space K) :
    ∃ d : ℤ, ∀ L : (space K).Line, (f.lineMap L).Isomorphic (L^d) :=
  (cyclic K).multiplier f

theorem numerical_rank [IsAlgClosed K] :
    Module.finrank ℝ (NOne (space K)) = 1 := by
  have := integral K
  obtain ⟨x,hx,_⟩ := planeChart_boundary K 0
  exact (cyclic K).rank_one (base K) (ample K) hx

theorem geometric_rank : Module.finrank ℝ (NOne (geom (base K))) = 1 := by
  have := geometric K
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ (base K))
  have : IsProjective (geomπ (base K)) := IsProjective.of_isPullback
    (IsPullback.of_hasPullback (base K) (geomBase K)) inferInstance
  let e := geometricIso K
  obtain ⟨x,hx,_⟩ := planeChart_boundary (AlgebraicClosure K) 0
  exact ((cyclic (AlgebraicClosure K)).of_iso e).rank_one (geomπ (base K))
    ((ample (AlgebraicClosure K)).pull_affine e.hom)
    ((e.inv.height_of_isClosedImmersion x).trans hx)

end DML.ProjectivePlane
