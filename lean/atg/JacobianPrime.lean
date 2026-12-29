module

public import CanonicalOpen
public import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion

/-! On a smooth surface every critical point lies on a critical
curve. Test the reciprocal of the Jacobian as a rational section of
the dual bundle at the discrete valuation rings of the surface. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function Order TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]

theorem divisor_through {L : X.Line} {s : X.Raw} (hs : L.Reg s)
    (hne : X.atGen s ≠ 0) (x : X) [IsNoetherianRing (X.Os x)]
    [IsIntegrallyClosed (X.Os x)] (h : ¬ IsUnit (s x)) :
    ∃ y : X, y ⤳ x ∧ IsDiscreteValuationRing (X.Os y) ∧ ¬ IsUnit (s y) := by
  by_contra! he
  have hi : L⁻¹.Regular x (X.atGen s)⁻¹ :=
    Regular.of_dvr fun y hy hd => (hs y).regular_inv (he y hy hd)
  obtain ⟨t,ht,et⟩ := regular_iff.mp hi
  apply h
  apply IsUnit.of_mul_eq_one (t x)
  apply X.toFn_injective x
  rw [map_mul,map_one,(hs x).toFn,ht.toFn,et,coeff_inv,← mul_inv,mul_inv_cancel₀]
  exact mul_ne_zero (L.coeff_ne_zero _) hne

variable {K : Type} [Field K] (π : X ⟶ Sp K) [Smooth π]
    (hd : topologicalKrullDim X = 2)

include π hd in
theorem height_dvr (y : X) [IsDiscreteValuationRing (X.Os y)] : height y = 1 := by
  have := π.isDomain_os y
  have he : (coheight y : WithBot ℕ∞) = 1 :=
    (ringKrullDim_stalk_eq_coheight y).symm.trans (IsDiscreteValuationRing.ringKrullDim_eq_one (X.Os y))
  have he' : coheight y = 1 := WithBot.coe_eq_coe.mp he
  have h : height y + 1 = (1 : ℕ∞) + 1 := by
    nth_rw 1 [← he']
    exact WithBot.coe_eq_coe.mp ((π.height_add_coheight y).trans hd)
  exact le_antisymm ((ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).mp h.le)
    ((ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).mp h.ge)

variable [CharZero K] (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
omit [CharZero K] in
include π hd in
theorem rank_two : SmoothN π 2 := by
  refine ⟨inferInstance,fun x => ?_⟩
  exact_mod_cast (π.rdim_eq_dim x).trans hd

include π hd hf in
theorem critical_prime (x : X) (hx : ¬ f.SmoothAt x) :
    ∃ y : X, y ⤳ x ∧ height y = 1 ∧ ¬ f.EtaleAt y := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherianRing (X.Os x) := (inferInstance : IsNoetherianRing (X.presheaf.stalk x))
  have := normal_of_smooth π x
  have h := rank_two π hd
  have hn : X.atGen (h.jacobian h hf) ≠ 0 := (show IsUnit (X.atGen (h.jacobian h hf)) from
    h.isUnit_jacobian h hf (etale_generic π h f hf)).ne_zero
  obtain ⟨y,hy,hdvr,hj⟩ := divisor_through (h.reg_jacobian h hf) hn x
    (fun hu => hx (etale_of_jacobian π h f hf x hu).smoothAt)
  exact ⟨y,hy,height_dvr π hd y,fun he => hj (h.isUnit_jacobian h hf he)⟩

end DML.Ramification
