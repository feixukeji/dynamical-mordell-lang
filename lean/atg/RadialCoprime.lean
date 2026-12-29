module
public import PencilGerm
public import TangentLine

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem germ_no_common_prime {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f]
    (p : space K) (hp : IsClosed {p}) (hfix : f p = p)
    (hs : (⇑f) ⁻¹' {p} = {p})
    (X Y : (space K).Os p)
    (hxy : maximalIdeal ((space K).Os p) = Ideal.span {X} ⊔ Ideal.span {Y})
    (q : (space K).Os p) (hq : Prime q)
    (hX : q ∣ DML.Ramification.germ f p hfix X)
    (hY : q ∣ DML.Ramification.germ f p hfix Y) : False := by
  classical
  have := integral K
  have := (base K).isRegularLocalRing p
  let I := (incl p).ker.comap f
  have hS : I.support = (incl p).ker.support := by
    apply SetLike.coe_injective
    dsimp only [I]
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Scheme.Hom.support_ker, (incl p).isClosedMap.isClosed_range.closure_eq,
      locus_range, hp.closure_eq, hs]
  have hI : I.stalk p =
      (maximalIdeal ((space K).Os p)).map (DML.Ramification.germ f p hfix) := by
    have aux (y : space K) (hy : f p = y) :
        ((incl p).ker.stalk y).map (f.mapOs' p y hy) =
          ((incl p).ker.stalk p).map (DML.Ramification.germ f p hfix) := by
      have he : y = p := hy.symm.trans hfix
      cases he
      rfl
    change ((incl p).ker.comap f).stalk p = _
    rw [Scheme.IdealSheafData.stalk_comap]
    rw [show ((incl p).ker.stalk (f p)).map (f.mapOs p) =
      ((incl p).ker.stalk p).map (DML.Ramification.germ f p hfix) from aux _ rfl]
    rw [stalk_at_prime]
  have hrad : (I.stalk p).radical = maximalIdeal ((space K).Os p) := by
    rw [← Scheme.IdealSheafData.stalk_radical, ← vanishingIdeal_support,
      hS, vanishingIdeal_support, Scheme.IdealSheafData.stalk_radical, stalk_at_prime]
    exact (maximalIdeal.isMaximal _).isPrime.radical
  let J : Ideal ((space K).Os p) := Ideal.span {q}
  have hj : J.IsPrime := Ideal.isPrime_span_singleton_of_prime hq
  have hle : I.stalk p ≤ J := by
    rw [hI, Ideal.map_le_iff_le_comap, hxy, sup_le_iff]
    constructor
    · apply Ideal.span_singleton_le_iff_mem _ |>.mpr
      exact Ideal.mem_span_singleton.mpr hX
    · apply Ideal.span_singleton_le_iff_mem _ |>.mpr
      exact Ideal.mem_span_singleton.mpr hY
  have heq : J = maximalIdeal ((space K).Os p) := by
    apply le_antisymm (le_maximalIdeal hj.ne_top)
    rw [← hrad]
    exact (Ideal.radical_mono hle).trans_eq hj.radical
  have hpr : (maximalIdeal ((space K).Os p)).IsPrincipal := by
    rw [← heq]
    exact inferInstanceAs ((Ideal.span {q}).IsPrincipal)
  have hh := finrank_cotangentSpace_le_one_iff.mpr hpr
  change embeddingDim ((space K).Os p) ≤ 1 at hh
  rw [plane_embedding_dim hp] at hh
  omega

end DML.ProjectivePlane
