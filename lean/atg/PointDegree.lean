module

public import CurveSectionDifference
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! The canonical section of a reduced closed point on a smooth
projective curve has degree one over an algebraically closed field. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory IsLocalRing Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] {π : C ⟶ Sp K} [IsProjective π]

theorem degree_one_at (h : SmoothN π 1) {x : C} (hx : IsClosed {x}) :
    ∃ (P : C.Line) (s : C.Raw), P.Reg s ∧ C.atGen s ≠ 0 ∧ degree P = 1 ∧
      (∀ y, y ≠ x → IsUnit (s y)) ∧ Ideal.span {s x} = maximalIdeal (C.Os x) := by
  have := h.smooth
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : SmoothOfRelativeDimension 1 π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨h.smooth,h.rdim⟩
  have := Lang.curve_nontrivial π
  have := π.isRegularLocalRing x
  have e := π.rdim_eq x
  rw [h.rdim,height_zero_of_closed hx,zero_add,Scheme.coheight_of_regular] at e
  have := dvr_of_embedding_dim (C.Os x) (by exact_mod_cast e.symm)
  have hcart := (Lang.curve_snc π hx (singleton_ne_univ x)).nc.isCartier
  let s := boundarySection ({x} : Set C)
  have cut := cuts_boundary hcart
  have unit (y : C) (hy : y ≠ x) : IsUnit (s y) :=
    (isUnit_boundarySection hx hcart).mpr hy
  obtain ⟨y,hy⟩ := exists_ne x
  have hn : s ≠ 0 := fun e => (unit _ hy).ne_zero (congrFun e _)
  have he : Ideal.span {s x} = maximalIdeal (C.Os x) := by
    have hker := stalk_at_prime x
    unfold incl at hker
    rw [Scheme.IdealSheafData.ker_subschemeι] at hker
    exact (cut.stalk x).symm.trans hker
  refine ⟨_,s,cut.reg,(gen_unit_of_ne cut.reg hn).ne_zero,?_,unit,he⟩
  rw [degree_eq_zeros π (dim_curve h) cut.reg hn]
  change (↑(∑ᶠ a : C, (vanishing s a).toNat) : ℤ) = 1
  rw [finsum_eq_single _ x (fun a ha => by rw [(vanishing_eq_zero a).mpr (unit a ha)]; rfl),
    vanishing,he]
  have hl := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (C.Os x) 1
  rw [pow_one,Nat.cast_one] at hl
  rw [hl]
  rfl

theorem degree_one_point (h : SmoothN π 1) :
    ∃ (P : C.Line) (s : C.Raw), P.Reg s ∧ C.atGen s ≠ 0 ∧ degree P = 1 := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨x,_,hx⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty (α := C))
  obtain ⟨P,s,hs,hn,hd,_⟩ := degree_one_at h hx
  exact ⟨P,s,hs,hn,hd⟩

end DML.Ramification
