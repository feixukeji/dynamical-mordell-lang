import ResidueCycle
import PairDivisor
import CanonicalFloor
import SingleFibreLength

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem exceptional_next_fibre {X : Scheme.{0}} (u : X ⟶ X) [IsFinite u]
    {z : X} (hz : z ∈ exceptionalPoints u) :
    IsClosed {u z} ∧ (⇑u) ⁻¹' {u z} = {z} := by
  obtain ⟨hc,n,hn,hfix,huniq⟩ := hz
  have hcl : IsClosed {u z} := by
    simpa using u.isClosedMap _ hc
  refine ⟨hcl, Set.Subset.antisymm ?_ (singleton_subset_iff.mpr rfl)⟩
  intro y hy
  change y = z
  apply huniq y
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply, show u y = u z from hy, ← iterate_succ_apply, hfix]

end DML.Ramification
