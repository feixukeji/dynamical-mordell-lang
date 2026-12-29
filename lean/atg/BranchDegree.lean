module

public import CurveGraphImage
public import FibreComparison
public import StablePlaces

/-! A totally ramified point on the map of normalizations gives a
lower bound for the local degree on the surface. The two image
curves can be singular, including at the chosen point. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}
open CategoryTheory.Limits OAI.NumberTheory.Transcendence.MixedTate
open scoped ENat

theorem CurveModel.degree_le_local [IsProjective π] {x y : X}
    (c : CurveModel π x) (e : CurveModel π y)
    (f : X ⟶ X) [IsFinite f] (u : c.C ⟶ e.C) [IsFinite u] [IsDominant u]
    (he : u ≫ e.map = c.map ≫ f) (z : c.C) (hc : IsClosed {u z})
    (hs : (⇑u) ⁻¹' {u z} = {z}) :
    (coverDegree u : ℕ∞) ≤ localLength f (c.map z) := by
  let T := pullback f e.map
  let a := pullback.fst f e.map
  let b := pullback.snd f e.map
  let v : c.C ⟶ T := pullback.lift c.map u he.symm
  have hv : v ≫ a = c.map := pullback.lift_fst ..
  have hb : v ≫ b = u := pullback.lift_snd ..
  have : IsFinite (v ≫ b) := by rw [hb]; infer_instance
  have : IsFinite v := IsFinite.of_comp v b
  have hbir := c.image_birat a v hv
  have hm := image_singleton_length e.smooth v hbir b u hb z hc hs
  have hle := (fibre_comparison v.imageι b (v.toImage z))
  rw [← Scheme.Hom.comp_apply,v.toImage_imageι,hm] at hle
  have := IsProjective.isProper π
  have := IsProjective.isProper (e.map ≫ π)
  let i := pointOfClosedPoint (e.map ≫ π) (u z) hc
  have hi : i ≫ e.map ≫ π = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have : IsClosedImmersion (i ≫ e.map) :=
    isClosedImmersion_of_comp_eq_id π _ (by rwa [Category.assoc])
  have hpoint : ∃ p, i p = b (v z) := by
    rw [← Scheme.Hom.comp_apply,hb]
    exact ⟨IsLocalRing.closedPoint K,pointOfClosedPoint_apply ..⟩
  have eq := fibre_pullback_le a b f e.map (.of_hasPullback ..) (v z) i hpoint
  rw [← Scheme.Hom.comp_apply,hv] at eq
  exact hle.trans_eq eq

theorem NormalizedChain.large_at_places [IsProjective π] {f : X ⟶ X} [IsFinite f]
    (c : NormalizedChain π f) {D : Set X} (hD : IsClosed D)
    (he : (⇑f) ⁻¹' D = D) (h : c.MarkedLow D) (hoff : ∀ i, c.x i ∉ D) :
    ∀ᶠ i in atTop, ∀ z ∈ c.places D (i+1),
      (coverDegree (c.step i) : ℕ∞) ≤ localLength f (c.ν (i+1) z) := by
  obtain ⟨N,hN⟩ := c.places_stable he h
  filter_upwards [eventually_ge_atTop N] with i hi
  intro z hz
  have hp : c.places D i ≠ univ := by
    intro hh
    have hx : genericPoint (c.E i) ∈ c.places D i := hh.ge (mem_univ _)
    exact hoff i ((c.curves i).generic ▸ hx)
  have := IsProjective.isProper (c.base i)
  have : IsNoetherian (c.E i) := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (c.base i)
  have : JacobsonSpace (c.E i) := LocallyOfFiniteType.jacobsonSpace (c.base i)
  have hc := (finite_closed_curve (dim_curve (c.curves i).smooth) (hD.preimage (c.ν i).continuous) hp).2
  have hz' : c.step i z ∈ c.places D i := (c.step_places he i).ge hz
  have hs := (hN i hi 1).2.2 z hz
  rw [NormalizedChain.down,NormalizedChain.down,Category.comp_id] at hs
  exact (c.curves (i+1)).degree_le_local (c.curves i) f (c.step i) (c.comm i)
    z (hc hz') hs

end DML.Ramification
