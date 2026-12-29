module

public import PrimeBoundary
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-! Integral morphisms, including projection along an infinite
algebraic extension, have no proper specializations inside a fibre. -/
@[expose] public section
namespace DML.IntegralFibers
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegralHom f]

theorem incomparable {x y : X} (hs : x ⤳ y) (he : f x = f y) : x = y := by
  obtain ⟨U,hU,hy,_⟩ := exists_isAffineOpen_mem_and_subset
    (show f y ∈ (⊤ : Y.Opens) from trivial)
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have hx : x ∈ V := hs.mem_open V.isOpen hy
  let p := hV.primeIdealOf ⟨x,hx⟩
  let q := hV.primeIdealOf ⟨y,hy⟩
  have hp : p ≤ q := (PrimeSpectrum.le_iff_specializes ..).mpr
    (((subtype_specializes_iff (⟨x,hx⟩ : V) (⟨y,hy⟩ : V)).mpr hs).map hV.isoSpec.hom.continuous)
  have eq : p = q := by
    apply hp.eq_or_lt.resolve_right
    intro hlt
    let g := (f.app U).hom
    let _ := g.toAlgebra
    have : Algebra.IsIntegral Γ(Y,U) Γ(X,V) := ⟨f.isIntegral_app U hU⟩
    have h := Ideal.IsIntegral.under_lt_under (R := Γ(Y,U)) (I := p.asIdeal)
      (J := q.asIdeal) hlt
    apply h.ne
    change (PrimeSpectrum.comap (f.app U).hom p).asIdeal =
      (PrimeSpectrum.comap (f.app U).hom q).asIdeal
    apply congrArg PrimeSpectrum.asIdeal
    rw [f.app_eq_appLE]
    exact (IsAffineOpen.comap_primeIdealOf_appLE (f := f) U hU V hV le_rfl hx).trans
      ((congrArg hU.primeIdealOf (Subtype.ext he)).trans
        (IsAffineOpen.comap_primeIdealOf_appLE (f := f) (x := y) U hU V hV le_rfl hy).symm)
  exact (hV.fromSpec_primeIdealOf ⟨x,hx⟩).symm.trans
    ((congrArg hV.fromSpec eq).trans (hV.fromSpec_primeIdealOf ⟨y,hy⟩))

theorem reflects_closed (x : X) (h : IsClosed {f x}) : IsClosed {x} := by
  apply isClosed_of_closure_subset
  intro y hy
  have hs := specializes_iff_mem_closure.mpr hy
  exact (incomparable f hs (show f y = f x from
    (hs.map f.continuous).mem_closed h rfl).symm).symm

include f in
theorem dim_le : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [Scheme.topologicalKrullDim_eq,Scheme.topologicalKrullDim_eq]
  apply Order.krullDim_le_of_strictMono f
  intro x y h
  have hs : f y ⤳ f x := Specializes.map h.le f.continuous
  exact lt_iff_le_not_ge.mpr ⟨hs,fun he =>
    h.ne (incomparable f h.le (hs.antisymm he).eq).symm⟩

end DML.IntegralFibers
