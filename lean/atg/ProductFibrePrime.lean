import ProductCriticalMap
import VerticalCriticalFibre

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem curve_height_one_generic {F : Scheme.{0}} [AlgebraicGeometry.IsIntegral F]
    (hd : topologicalKrullDim F = 1) (w : F) (hw : Order.height w = 1) :
    w = genericPoint F := by
  have hg : Order.height (genericPoint F) = 1 := WithBot.coe_eq_coe.mp
    ((Scheme.dim_eq_height (x := genericPoint F) (fun z => genericPoint_specializes z)).symm.trans hd)
  by_contra hn
  have hle : w ≤ genericPoint F := genericPoint_specializes w
  have hlt : w < genericPoint F := lt_iff_le_not_ge.mpr
    ⟨hle, fun h => hn ((show w ⤳ genericPoint F from h).antisymm
      (genericPoint_specializes w)).eq⟩
  have hh := Order.height_strictMono hlt
    ((Order.height_mono hle).trans_lt (by rw [hg]; exact ENat.one_lt_top))
  rw [hw,hg] at hh
  exact (lt_irrefl _ hh)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
theorem prime_fibre_unique {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    {x x' : X} (hx : Order.height x = 1) (hx' : Order.height x' = 1)
    (hy : IsClosed {p x}) (he : p x' = p x) : x' = x := by
  classical
  have := IsProjective.isProper ρ
  let i := pointOfClosedPoint ρ (p x) hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  let j := pullback.fst p i
  have : IsClosedImmersion j := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback p i).flip (inferInstance : IsClosedImmersion i)
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) := inferInstance
  have hd := dim_curve (fibre_smoothn π dim ρ w p hp i)
  let z := IsLocalRing.closedPoint K
  have hi' : i z = p x := pointOfClosedPoint_apply ..
  have ex (a : X) (ha : p a = p x) : ∃ b, j b = a := by
    have hr : a ∈ range (⇑j) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨z, hi'.trans ha.symm⟩
    exact hr
  obtain ⟨b,hb⟩ := ex x rfl
  obtain ⟨b',hb'⟩ := ex x' he
  have h1 : Order.height b = 1 := by
    rw [← j.height_of_isClosedImmersion b, hb, hx]
  have h2 : Order.height b' = 1 := by
    rw [← j.height_of_isClosedImmersion b', hb', hx']
  have hbb : b' = b := (curve_height_one_generic hd b' h2).trans
    (curve_height_one_generic hd b h1).symm
  exact hb'.symm.trans ((congrArg j hbb).trans hb)

end DML.Product
