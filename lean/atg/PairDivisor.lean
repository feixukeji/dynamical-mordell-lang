module

public import PairEtale

/-! On a curve the pullback of the critical point itself divides
the product of the two Jacobians. No multiplicity loss occurs. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral D]
    {π : X ⟶ Sp K} [IsProjective π] {q : D ⟶ Sp K} [IsProjective q]
    (h : SmoothN π 1) (w : SmoothN q 1)
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π)
    {x : X} {n : ℕ}
    (hn : ProjectivePlane.DirectionLate f x n)
    (k : ℕ) (u : Fin 2 → (D ⟶ X)) [∀ i, IsDominant (u i)]
    (hu : ∀ i, u i ≫ π = q)
    (hi : Function.Injective (fun i => u i ≫ morphismIterate f (k+n)))
    (G : D ⟶ X) (he : ∀ i, u i ≫ morphismIterate f (k+n+1) = G)
    (hx : IsClosed {x}) (hr : ¬ f.EtaleAt x)

include h w hf hn hu hi he hx hr

theorem pair_divisor :
    ∃ P : X.Line, degree P = 1 ∧
      Eff ((∏ i, canonical q / (u i).lineMap (canonical π)) /
        (u 0 ≫ morphismIterate f k).lineMap P) := by
  have := w.smooth
  have := iterate_dominant f k
  obtain ⟨P,s,hs,hsn,hd,hu',hspan⟩ := degree_one_at h hx
  refine ⟨P,hd,?_⟩
  have hj : s x ∣ h.jacobian h hf x := by
    rw [← Ideal.mem_span_singleton,hspan]
    exact fun hh => hr (etale_of_det h h f hf x hh)
  let p := u 0 ≫ morphismIterate f k
  let J (i) := h.jacobian w (hu i)
  have ht := product_regular (fun i => canonical q / (u i).lineMap (canonical π))
    J (fun i => h.reg_jacobian w (hu i))
  have nz : D.atGen (p.rawMap s) ≠ 0 := by
    rw [Scheme.Hom.atGen_rawMap]
    exact (map_ne_zero _).mpr hsn
  apply (eff_iff_dvr q).mpr
  refine ⟨_,div_ne_zero (show D.atGen (∏ i, J i) ≠ 0 from ?_) nz,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => jacobian_ne_zero h w (u i) (hu i) _
  intro t _
  have hnz : p.rawMap s t ≠ 0 := (reg_ne_zero_iff (hs.pull p) t).mp
    (fun e => nz (by rw [e,map_zero]))
  apply regular_ratio (hs.pull p) ht t hnz
  by_cases eh : p t = x
  · obtain ⟨i,hi'⟩ := pair_jacobian h w f hf hn k u hu hi G he t (closed_curve_dvr w t) eh
    have hm : s (p t) ∣ h.jacobian h hf (p t) := by rw [eh]; exact hj
    rw [Finset.prod_apply]
    exact ((map_dvd (p.mapOs t) hm).trans hi').trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  · exact ((p.isUnit_rawMap _ t).mpr (hu' _ eh)).dvd

end DML.Ramification
