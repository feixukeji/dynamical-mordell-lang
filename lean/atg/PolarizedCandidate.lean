import GeometricLayer
import WanderingDML
import LogObstruction

/-! Apply §7 directly to the layers of a hypothetical bad orbit.
No splitting data, degree formula, genus or normalization assumptions
are required of the candidate. -/
noncomputable section
namespace DML.ArithmeticCandidate
open AlgebraicGeometry CategoryTheory Set Function Filter Asymptotics
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable (t : ArithmeticCandidate)

theorem geometric_failure :
    ¬ FieldDML (geomπ t.r.c.π) t.geometricMap
      (Extension.over t.r.c.π t.r.c.f t.r.c.over (geomBase t.K)) := by
  intro h
  let j := geomProj t.r.c.π
  obtain ⟨z,hz⟩ := j.surjective (t.r.u.val t.r.z)
  have he : t.geometricMap ≫ j = j ≫ t.r.c.f :=
    (Extension.square t.r.c.π t.r.c.f t.r.c.over (geomBase t.K)).w.symm
  apply t.layer_bad
  rw [← hz,← lift_visits j he]
  exact FieldDML.to_scheme _ _ _ h _ _ ((t.r.c.chain.layer 0).minimal.closed.preimage j.continuous)

variable [IsProjective t.r.c.π] [Smooth t.r.c.π]
    {H : (geom t.r.c.π).Line} (ha : H.IsAmple) {d : ℕ}
    (hd : 1 < d) (hp : (t.geometricMap.lineMap H).Isomorphic (H^d))

include ha hp hd in
theorem recurrent_degree {x : geom t.r.c.π} (hx : x ∈ primes t.geometricMap)
    (hi : Function.Injective (fun n : ℕ => (⇑t.geometricMap)^[n] x))
    (hself : 0 < weight (primeLine x) x)
    {M : ℕ → ℕ} (hm : ∀ k, MultiplicityBound x t.geometricMap k (M k))
    (hsmall : (fun k => (M k : ℝ)) =o[atTop] (fun k => (d : ℝ)^k)) :
    ∃ B : ℤ, ∃ᶠ i in atTop, weight H (t.layerPoint i) ≤ B := by
  have := t.geometric
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ t.r.c.π)
  have dim := (Extension.dimension t.r.c.π (geomBase t.K) (geomProj t.r.c.π)
    (geomπ t.r.c.π) (.of_hasPullback ..)).trans t.r.c.dim
  have bad := exclude_prime_chain dim t.geometricMap
    (Extension.over t.r.c.π t.r.c.f t.r.c.over (geomBase t.K)) ha hd hp hx hi hself hm hsmall
    t.layerPoint t.layerPoint_height t.layerPoint_injective t.layerPoint_step t.layerPoint_low
  by_contra! h
  apply bad
  exact tendsto_atTop.mpr fun B => (h B).mono fun _ hh => hh.le

include ha hp in
theorem wandering_on_closure :
    ∃ x ∈ primes t.geometricMap, hull t.geometricMap (t.geometricMap x) = univ ∧
      Function.Injective (fun n : ℕ => (⇑t.geometricMap)^[n] x) := by
  have := t.geometric
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ t.r.c.π)
  have dim := (Extension.dimension t.r.c.π (geomBase t.K) (geomProj t.r.c.π)
    (geomπ t.r.c.π) (.of_hasPullback ..)).trans t.r.c.dim
  have hn : numClass (t.geometricMap.lineMap H) = (d:ℤ) • numClass H := by
    rw [numClass_congr (geomπ t.r.c.π) hp,numClass_pow (geomπ t.r.c.π),natCast_zsmul]
  obtain ⟨x,hx,hfull,hi,_⟩ := late_from_failure (geomπ t.r.c.π) dim t.geometricMap
    _ ha hn t.geometric_failure
  exact ⟨x,hx,hfull,hi⟩

end DML.ArithmeticCandidate
