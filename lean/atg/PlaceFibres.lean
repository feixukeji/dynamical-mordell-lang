module

public import StablePlaces
public import SingleFibreLength

@[expose] public noncomputable section
namespace DML.Ramification.NormalizedChain
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry

theorem place_lengths {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X}
    (c : NormalizedChain π f) {D : Set X} (hD : IsClosed D)
    (he : (⇑f) ⁻¹' D = D) (h : c.MarkedLow D) (hoff : ∀ i, c.x i ∉ D) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ k : ℕ, ∀ z ∈ c.places D (i+k),
      letI := (c.finite_down i k).2
      localLength (c.down i k) z = (coverDegree (c.down i k) : ℕ∞) := by
  classical
  obtain ⟨N,hN⟩ := c.places_stable he h
  refine ⟨N, ?_⟩
  intro i hi k z hz
  have := (c.finite_down i k).1
  have := (c.finite_down i k).2
  have hs := (c.curves (i+k)).smooth
  have ht := (c.curves i).smooth
  have := hs.smooth
  have := ht.smooth
  have : Flat (c.down i k) := (c.down i k).flat_of_smooth_lqf (c.base (i+k)) (c.base i)
    (fun x => by rw [ht.rdim,hs.rdim])
  have hp : c.places D i ≠ univ := by
    intro hh
    have hx : genericPoint (c.E i) ∈ c.places D i := hh.ge (mem_univ _)
    exact hoff i ((c.curves i).generic ▸ hx)
  have := IsProjective.isProper (c.base i)
  have : IsNoetherian (c.E i) := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (c.base i)
  have : JacobsonSpace (c.E i) := LocallyOfFiniteType.jacobsonSpace (c.base i)
  have hc := (finite_closed_curve (dim_curve ht) (hD.preimage (c.ν i).continuous) hp).2
  have hz' : c.down i k z ∈ c.places D i := by
    rw [← c.down_places he] at hz
    exact hz
  have hclosed : IsClosed {c.down i k z} := hc hz'
  exact singleton_length (c.base i) (c.down i k) z hclosed ((hN i hi k).2.2 z hz)

end DML.Ramification.NormalizedChain
