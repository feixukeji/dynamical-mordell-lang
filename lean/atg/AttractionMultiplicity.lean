module

public import PeriodicMaximum
public import WanderingMultiplicity

/-! Refined form of the multiplicity estimate in §8. Points with singleton
return fibres need not be avoided if their attraction rate is strictly
below the weight of the corresponding return map. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Filter Topology Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    {x : X} (hx : Order.height x = 1)
    (hi : Function.Injective (fun k : ℕ => (⇑f)^[k] x))
    (he : Disjoint (closure {x}) (maximalCycles f d))

include dim hf ha hd hp hi he

include hx in
theorem attraction_depth :
    ∃ b C : ℝ, 1 ≤ b ∧ b < d ∧ 1 ≤ C ∧
      ∀ z : X, IsClosed {z} → ∀ k, (depth f x z k : ℝ) ≤ C * b^k := by
  obtain ⟨_,_,_⟩ := wandering_map_data π dim f hf ha hd hp hi
  have hr := polarized_rank π dim f hf ha hd hp
  apply depth_of_periodic_rates π dim f hf ha hd hp hx hi
  rintro z hz ⟨a,hpos,hz'⟩
  exact periodic_maximum_gap π dim f hx hi hd hr he hz hpos hz'

include hx in
theorem attraction_multiplicity :
    ∃ M : ℕ → ℕ, (∀ k, MultiplicityBound x f k (M k)) ∧
      (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k) := by
  obtain ⟨b,C,hb,hbd,hC,hv⟩ := attraction_depth π dim f hf ha hd hp hx hi he
  obtain ⟨_,_,_⟩ := wandering_map_data π dim f hf ha hd hp hi
  exact ⟨fun k => ⌊C * b^k⌋₊,fun k => bounded_by_depth f (rank_two π dim) hx
    (fun z hz => Nat.le_floor (hv z hz k)),rate_small hb hbd hC⟩

theorem small_of_rate_gap (hc : x ∈ primes f) (hpos : 0 < weight (primeLine x) x) :
    SmallBranch f d :=
  ⟨x,hc,hi,hpos,attraction_multiplicity π dim f hf ha hd hp hc.1 hi he⟩

end DML.Ramification
