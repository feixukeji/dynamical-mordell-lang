import RationalProductFibre
import PrimeIntersectionSign

/-! A contraction to one closed point commutes with any self-map
which preserves the contracted fibre. -/
noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Vojta.Geometry
variable {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProper π] [IsProjective ρ]
    (s : X ⟶ Y) (hs : s ≫ ρ = π) (hb : Birat s)
    (hn : ∀ z : Y, IsIntegrallyClosed (Y.Os z))
    {p : Y} (hc : IsClosed {p}) {D : Set X}
    (hD : (⇑s) ⁻¹' {p} = D)
    (hu : ∀ x : X, x ∉ D → (⇑s) ⁻¹' {s x} = {x})
    (f : X ⟶ X) (hf : f ≫ π = π) (hpres : MapsTo f D D)

include hs hb hn hc hD hu hf hpres

theorem contract_return : ∃ g : Y ⟶ Y, g ≫ ρ = ρ ∧ s ≫ g = f ≫ s := by
  have := IsProjective.isProper ρ
  have he : (f ≫ s) ≫ ρ = π := by rw [Category.assoc,hs,hf]
  let i := pointOfClosedPoint ρ p hc
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have hic : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have hip : i (IsLocalRing.closedPoint K) = p := pointOfClosedPoint_apply ..
  apply proper_fibre_descend π ρ ρ s (f ≫ s) hs he hb hn
  intro x y heq
  by_cases h : x ∈ D
  · let v : X ⟶ pullback ρ ρ := pullback.lift s (f ≫ s) (hs.trans he.symm)
    have h₁ : v ≫ pullback.fst ρ ρ = s := pullback.lift_fst ..
    have h₂ : v ≫ pullback.snd ρ ρ = f ≫ s := pullback.lift_snd ..
    have hx : s x = p := hD.ge h
    have hy : y ∈ D := hD.le (show s y = p from heq.symm.trans hx)
    change v x = v y
    apply rational_product_fibre ρ ρ i hi
    · rw [← Scheme.Hom.comp_apply,h₁,hip,hx]
    · rw [← Scheme.Hom.comp_apply,h₁,hip,← heq,hx]
    · rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,h₂,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
      exact (show s (f x) = p from hD.ge (hpres h)).trans
        (show s (f y) = p from hD.ge (hpres hy)).symm
  have hy : y = x := (hu x h).le heq.symm
  rw [hy]

end DML.Ramification
