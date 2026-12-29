module

public import PencilProjection
public import PointDirection
public import RayCoordinates

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}

theorem projection_exists (hc : IsClosed {p}) : Nonempty (Projection hc) := by
  obtain ⟨a,b,ha,hab⟩ := projection_forms p hc
  let i := (punctured hc).ι
  have h := ray_generates p a b ha i (off_vertex hc)
  refine ⟨⟨directionMap (puncturedBase hc) _ h, directionMap_over _ h,
    directionMap_pull _ h, ?_⟩⟩
  intro u v hu hv
  exact (ray_direction_eq_iff i i a b u v h h hu hv).trans
    (ray_coordinates p hc a b ha hab (u ≫ i) (v ≫ i)
      (by rw [Category.assoc]; exact hu) (by rw [Category.assoc]; exact hv)
      (off_vertex hc _) (off_vertex hc _))

end DML.ProjectivePlane
