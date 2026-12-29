import HorizontalMap
import ContractedJacobian
import FlatProjection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) [IsProjective π] (h : SmoothN π 1)
    (q : Y ⟶ Sp K) [IsProjective q] (w : SmoothN q 1)
    (u : Y ⟶ X) (hu : u ≫ π = q)

include π h q w hu

omit [IsAlgClosed K] [CharZero K] in
theorem curve_map_nonconstant (nc : ∃ a b : Y, u a ≠ u b) : IsFinite u ∧ IsDominant u := by
  have := h.smooth
  have := w.smooth
  have : SmoothOfRelativeDimension 1 q :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, w.rdim⟩
  have := IsProjective.isProper π
  have := IsProjective.isProper q
  have : IsProper (u ≫ π) := by rw [hu]; infer_instance
  have : IsProper u := IsProper.of_comp u π
  have : IsFinite u := Lang.curve_finMap q u nc
  have := LocallyOfFiniteType.jacobsonSpace π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have : IsDominant u := by
    by_contra hnd
    have hr : Set.range (⇑u) ≠ Set.univ := by
      intro hr
      apply hnd
      exact ⟨by change Dense (Set.range (⇑u)); rw [hr]; exact dense_univ⟩
    have hc := (finite_closed_curve (dim_curve h) u.isClosedMap.isClosed_range hr).2
    have he : ∀ a : Y, u a = u (genericPoint Y) := by
      intro a
      exact ((genericPoint_specializes a).map u.continuous).mem_closed
        (hc (Set.mem_range_self _)) (Set.mem_singleton _)
    obtain ⟨a,b,hab⟩ := nc
    exact hab ((he a).trans (he b).symm)
  exact ⟨inferInstance,inferInstance⟩

theorem curve_canonical_inequality [IsFinite u] [IsDominant u] :
    (coverDegree u : ℤ) * degree (canonical π) ≤ degree (canonical q) := by
  have := h.smooth
  have := w.smooth
  have : Flat u := u.flat_of_smooth_lqf q π (fun z => by rw [h.rdim,w.rdim])
  let J := h.jacobian w hu
  have hreg : (canonical q / u.lineMap (canonical π)).Reg J := h.reg_jacobian w hu
  have hn : J ≠ 0 := fun he => jacobian_ne_zero h w u hu (genericPoint Y) (congrFun he _)
  have he := degree_eq_zeros q (dim_curve w) hreg hn
  rw [degree_div q (dim_curve w),flat_projection π (dim_curve h) q (dim_curve w) u hu] at he
  omega

theorem curve_map_constant (hy : degree (canonical q) < 0) (hx : 0 ≤ degree (canonical π)) :
    ∀ a b : Y, u a = u b := by
  by_contra! nc
  obtain ⟨_,_⟩ := curve_map_nonconstant π h q w u hu nc
  have he := curve_canonical_inequality π h q w u hu
  exact hy.not_ge ((mul_nonneg (Int.natCast_nonneg _) hx).trans he)

end DML.Ramification
