module

public import DivisorFrame

/-! On a factorial affine open the prime elements give rational
uniformizers which are units at every other height-one point of the open. -/
@[expose] public noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)

theorem germ_eq (x : U) (b : Γ(X,U)) :
    X.toFn x (X.germOs U x x.property b) = (X.germToFunctionField U) b :=
  X.algebraMap_germ_eq_germToFunctionField x.property b

omit [Nonempty U] in
theorem affine_height (x : U) [IsDiscreteValuationRing (X.Os x)] :
    (hU.primeIdealOf x).asIdeal.height = 1 := by
  let _ := (X.germOs U x x.property).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hU.primeIdealOf x).asIdeal :=
    hU.isLocalization_stalk x
  have he := IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf x).asIdeal (X.Os x)
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at he
  exact WithBot.coe_eq_coe.mp he.symm

include hU in
theorem affine_parameter [UniqueFactorizationMonoid Γ(X,U)] (x : U)
    [IsDiscreteValuationRing (X.Os x)] (hx : Order.height x.val = 1) :
    ∃ t : X.Os x, Irreducible t ∧ ∀ y : U, Order.height y.val = 1 →
      y.val ≠ x.val → LocalUnit y.val (X.toFn x t) := by
  let P := (hU.primeIdealOf x).asIdeal
  have := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (affine_height hU x)
  let b := Submodule.IsPrincipal.generator P
  have hP : Ideal.span {b} = P := Submodule.IsPrincipal.span_singleton_generator _
  let _ := (X.germOs U x x.property).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) P := hU.isLocalization_stalk x
  refine ⟨X.germOs U x x.property b,?_,?_⟩
  · apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    have he := IsLocalization.AtPrime.map_eq_maximalIdeal P (X.Os x)
    rw [← hP,Ideal.map_span,image_singleton] at he
    exact he.symm
  intro y hy hn
  rw [germ_eq x,← germ_eq y]
  apply LocalUnit.of_unit
  let Q := (hU.primeIdealOf y).asIdeal
  let _ := (X.germOs U y y.property).toAlgebra
  have : IsLocalization.AtPrime (X.Os y) Q := hU.isLocalization_stalk y
  apply (IsLocalization.AtPrime.isUnit_to_map_iff (X.Os y) Q b).mpr
  intro h
  have hle : P ≤ Q := by rw [← hP,Ideal.span_singleton_le_iff_mem]; exact h
  have he : hU.primeIdealOf x ⤳ hU.primeIdealOf y :=
    (PrimeSpectrum.le_iff_specializes ..).mp hle
  have hs := he.map hU.fromSpec.continuous
  rw [hU.fromSpec_primeIdealOf,hU.fromSpec_primeIdealOf] at hs
  exact hn (prime_eq_of_mem hx hy (specializes_iff_mem_closure.mp hs))

end DML.Picard
