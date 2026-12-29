module

public import GeometricBoundary

/-! Transport both the boundary and the degree comparison across
the identification of the algebraic closures. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K L : Type} [Field K] [Field L] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}} {π : X ⟶ Sp K} [IsProjective π]
    {q : Y ⟶ Sp L} {e : Sp L ⟶ Sp K} [IsIso e]
    {j : Y ⟶ X} [IsIso j]

theorem transport_boundary (sq : IsPullback j q π e) (y : Y)
    (hx : Order.height (j y) = 1) {D : Set X} (hD : IsClosed D) (hyD : j y ∉ D)
    (hn : ¬ LogGeneral (incl (j y) ≫ π) ((⇑(incl (j y))) ⁻¹' D))
    {H : X.Line} (ha : H.IsAmple) :
    Order.height y = 1 ∧ ¬ LogGeneral (incl y ≫ q) ((⇑(incl y)) ⁻¹' (⇑j ⁻¹' D)) ∧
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
  have hne : (⇑(incl (j y))) ⁻¹' D ≠ univ := by
    intro hh
    have h : incl (j y) (genericPoint _) ∈ D := hh.ge (mem_univ _)
    rw [locus_generic] at h
    exact hyD h
  have hpre : (⇑(incl y)) ⁻¹' (⇑j ⁻¹' D) = (⇑u) ⁻¹' ((⇑(incl (j y))) ⁻¹' D) := by
    ext z
    simp only [mem_preimage,← Scheme.Hom.comp_apply,hu]
  rw [hpre]
  refine ⟨hy,fun h => hn ((canonicalSpec.logGeneral_baseChange
    (hD.preimage (incl (j y)).continuous) hne hpb).mp h),?_⟩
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
