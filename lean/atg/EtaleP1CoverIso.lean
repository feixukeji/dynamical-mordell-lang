import EtaleCoverCanonical
import CanonicalFloor
import ExpandingDegree

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
theorem etale_p1_cover_iso {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {D : Scheme.{0}} [AlgebraicGeometry.IsIntegral D]
    (a : D ⟶ source K) [IsFinite a] [IsDominant a] [Etale a]
    [IsProjective (a ≫ lineBase K)] (w : SmoothN (a ≫ lineBase K) 1) :
    IsIso a := by
  have := Line.integral_source K
  have := (Line.source_smooth K).smooth
  have : IsProjective (lineBase K) := inferInstance
  have hh := canonical_floor w
  have he := canonical_degree_etale_cover (lineBase K) (Line.source_smooth K) a w
  rw [p1_canonical_degree] at he
  rw [he] at hh
  have hd : coverDegree a ≤ 1 := by omega
  exact degree_one_iso (normal_of_smooth (lineBase K)) a hd

end DML.Ramification
