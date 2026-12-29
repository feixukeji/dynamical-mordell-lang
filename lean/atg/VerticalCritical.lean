module

public import ProjectionJet
public import VerticalOrbit
public import VerticalSquare
public import VerticalRamification

/-! Critical vertical curves project to critical directions. A square
at the generic point would stay a square at the point of a transversal,
where a local parameter pulls back to a parameter. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {p : space K} {hc : IsClosed {p}} {f : space K ⟶ space K} {d : ℕ}
    (B : PencilBase f hc d)
    [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
open IsLocalRing TopologicalSpace

include hf

theorem vertical_critical {z : (punctured hc).toScheme}
    (hz : (punctured hc).ι z ∈ primes f) (hy : IsClosed {B.map z}) :
    ¬ B.b.EtaleAt (B.map z) := by
  intro het
  have := punctured_integral hc
  have := IsProjective.isProper (base K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (base K)
  have := punctured_finite_type hc
  have : NoetherianSpace (punctured hc).toScheme := inferInstanceAs
    (NoetherianSpace (punctured hc : Set (space K)))
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (puncturedBase hc)
  obtain ⟨hx,he⟩ := vertical_fibre B.toProjection z hz.1 hy
  obtain ⟨L,s,hs,hm,hn⟩ := line_section_simple_at _ hy
  have hsq := vertical_ramification B hf hz het
  have hs' : B.map.rawMap s z ∈ maximalIdeal ((punctured hc).toScheme.Os z)^2 :=
    hsq (Ideal.mem_map_of_mem (B.map.mapOs z) hm)
  obtain ⟨σ,hσ,_⟩ := B.toProjection.transversal
  have ht : σ (B.map z) ∈ closure {z} := by
    rw [he]
    exact congrArg (fun a : source K ⟶ source K => a (B.map z)) hσ
  exact pullback_not_square B.map σ hσ (B.map z) L s hn
    (square_at_specialization (puncturedBase hc) (punctured_smoothN hc) hx (hs.pull B.map)
      hs' _ ht)

theorem wandering_horizontal (h : LinePCF B.b) {z : (punctured hc).toScheme}
    (hz : (punctured hc).ι z ∈ primes f)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] ((punctured hc).ι z))) :
    ¬ IsClosed {B.map z} := by
  intro hy
  exact pcf_no_wandering h (vertical_critical B hf hz hy) (vertical_injective B hz.1 hy hi)

theorem wandering_not_ray (h : LinePCF B.b) {x : space K} (hx : x ∈ primes f)
    (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] x)) :
    ∀ l : Line K, p ∈ l.carrier → x ∉ l.carrier := by
  intro l hl hxl
  have hne : x ≠ p := fun e =>
    one_ne_zero (hx.1.symm.trans (height_zero_of_closed (e.symm ▸ hc)))
  let z : (punctured hc).toScheme := ⟨x,hne⟩
  obtain ⟨y,hy,he⟩ := line_is_projection_fibre B.toProjection l hl
  have eq : B.map z = y := he.ge hxl
  exact wandering_horizontal B hf h (z := z) hx hi (by rw [eq]; exact hy)

end DML.ProjectivePlane
