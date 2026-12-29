import NegativeContraction
import NegativePolarization
import ContractionPicard

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Picard
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
variable [GeometricallyIntegral π] (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (ρ : Y ⟶ Sp K) [IsProjective ρ] [Smooth ρ] [GeometricallyIntegral ρ]
    (dy : topologicalKrullDim Y = 2)
    (s : X ⟶ Y) [IsProper s] (hs : s ≫ ρ = π) (hb : Birat s)
    {x : X} (hx : x ∈ NegativePrime X) {p : Y} (hc : IsClosed {p})
    (hD : (⇑s) ⁻¹' {p} = closure {x})
    (hiso : ∀ z, z ∉ closure {x} → s z ∈ isoLocus s)

include π dim f hf ha hd hp ρ dy hs hb hx hc hD hiso

theorem polarized_contraction :
    ∃ n : ℕ, 0<n ∧ ∃ g : Y ⟶ Y, g ≫ ρ = ρ ∧
      morphismIterate f n ≫ s = s ≫ g ∧ IsFinite g ∧ IsDominant g ∧
      (⇑g) ⁻¹' {p} = {p} ∧
      (∃ (M : Y.Line) (a : ℤ), (s.lineMap M).Isomorphic (H * (primeLine x)^a) ∧
        (g.lineMap M).Isomorphic (M^(d^n))) ∧
      ∀ hg : g ≫ ρ = ρ, FieldDML ρ g hg → FieldDML π f hf := by
  have hdeg := expanding_degree π f hf dim ha hd hp
  obtain ⟨n,hn,hret,g,hg,hcomm,hfin,hdom,hgp,hDML⟩ :=
    negative_contraction π dim f hf hdeg ρ dy s hs hb hx hc hD hiso
  have := hb.isDominant
  have := surjective_of_isDominant_of_isClosed_range s s.isClosedMap.isClosed_range
  obtain ⟨M,a,hM⟩ := contraction_picard π ρ dim dy s hs hx.1 hiso H
  have hh := hM.mul (LineBundle.Isomorphic.refl ((primeLine x)^(-a)))
  rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at hh
  let F := morphismIterate f n
  have hF : F ≫ π = π := iterate_over f π hf n
  have hdim := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hdim.rdim,hdim.rdim])
  obtain ⟨_,_⟩ := finite_flat_iterate f n
  have := iterate_dominant f n
  have he := polarization_descends π dim F hF ha (polarized_iterate f hp n)
    ρ dy s hb g hcomm hx.1 hx.2 hret hh
  exact ⟨n,hn,g,hg,hcomm,hfin,hdom,hgp,⟨M,-a,hh,he⟩,hDML⟩

end DML.Ramification
