module

public import IteratedBranch
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.ResolutionIndependence
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy

/-! Transport prime curves and their degree bounds when identifying
two algebraic closures. The field maps may differ. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem map_iso_of_integral {K L : Type} [Field K] [Field L] [IsAlgClosed K] (τ : K →+* L) (h : τ.IsIntegral) :
    IsIso (Sp.map τ) := by
  let e := RingEquiv.ofBijective τ (IsAlgClosed.ringHom_bijective_of_isIntegral τ h)
  refine ⟨Sp.map e.symm.toRingHom,?_,?_⟩
  · change Sp.map e.toRingHom ≫ _ = _
    rw [← Sp.map_comp,show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
      RingHom.ext e.apply_symm_apply,Sp.map_id]
  · change _ ≫ Sp.map e.toRingHom = _
    rw [← Sp.map_comp,show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
      RingHom.ext e.symm_apply_apply,Sp.map_id]

theorem closed_field_iso {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ L] (τ : K →+* L) : IsIso (Sp.map τ) := by
  let _ := τ.toAlgebra
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := L) K
  exact map_iso_of_integral τ (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral K L))

variable {K L : Type} [Field K] [Field L] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}} {π : X ⟶ Sp K} [IsProjective π]
    {q : Y ⟶ Sp L} {e : Sp L ⟶ Sp K} [IsIso e]
    {j : Y ⟶ X} [IsIso j]

theorem transport_prime (sq : IsPullback j q π e) (y : Y)
    (hx : Order.height (j y) = 1) (hn : ¬ LogGeneral (incl (j y) ≫ π) ∅)
    {H : X.Line} (ha : H.IsAmple) :
    Order.height y = 1 ∧ ¬ LogGeneral (incl y ≫ q) ∅ ∧
      weight H (j y) ≤ weight (j.lineMap H) y := by
  have hy : Order.height y = 1 := by rwa [j.height_of_isClosedImmersion] at hx
  have hr : range (incl y ≫ j) = range (incl (j y)) := by
    have h := (genericPoint_spec (locus y)).image (incl y ≫ j).continuous
    rw [image_univ,(incl y ≫ j).isClosedMap.isClosed_range.closure_eq,
      Scheme.Hom.comp_apply,locus_generic] at h
    exact (locus_range _).trans h |>.symm
  obtain ⟨u,_,hu⟩ := presentation_iso hr
  have hpb : IsPullback u (incl y ≫ q) (incl (j y) ≫ π) e := by
    apply IsPullback.of_horiz_isIso
    exact ⟨by rw [← Category.assoc,hu,Category.assoc,sq.w,Category.assoc]⟩
  have := IsProjective.of_isClosedImmersion (incl (j y))
  have := IsProjective.comp (incl (j y)) π
  have := IsProjective.isProper (incl (j y) ≫ π)
  have := geom_integral_of_closed (incl (j y) ≫ π)
  refine ⟨hy,fun h => hn ((canonicalSpec.logGeneral_baseChange isClosed_empty
    empty_ne_univ hpb).mp h),?_⟩
  have := IsProjective.of_isClosedImmersion u
  have := IsProjective.comp u (incl (j y) ≫ π)
  have h₁ : ∀ b : Fin 1 → (locus (j y)).Fn,
      ∑ i, (1 : (locus y).Fn) * u.mapFn (b i) = 0 → ∀ i, b i = 0 := by
    intro b hb
    simpa only [Fin.sum_univ_one,one_mul,map_eq_zero_iff _ u.mapFn.injective,
      Fin.forall_fin_one] using hb
  have h := curve_projection (incl (j y) ≫ π) (locus_dim y hy) (locus_dim (j y) hx)
    u (ha.pull_affine (incl (j y))) (fun _ : Fin 1 => 1) h₁
  rw [Nat.cast_one,one_mul] at h
  change _ ≤ degree ((u.lineMap.comp (incl (j y)).lineMap) H) at h
  rw [← Scheme.Hom.comp_lineMap,hu,Scheme.Hom.comp_lineMap] at h
  exact h

end DML.Ramification
