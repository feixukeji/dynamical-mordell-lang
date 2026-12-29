module

public import WeightOpen
import Mathlib.Tactic.Ring

/-! At independent weights, checking the coordinate functions
suffices for all rational functions. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]
namespace Chart

variable {C : Chart K F} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}

theorem Fits.scale {φ : F →ₐ[K] F} {d : ℕ} (h : C.Fits φ d w)
    (c : ℝ) (hc : 0 < c) : C.Fits φ d (c • w) := by
  constructor
  · rw [C.scale_value _ _ _ hc,h.1,Prod.smul_fst,smul_eq_mul]; ring
  · rw [C.scale_value _ _ _ hc,h.2,Prod.smul_snd,smul_eq_mul]; ring

theorem Fits.unscale {φ : F →ₐ[K] F} {d : ℕ} {c : ℝ} (hc : 0 < c)
    (h : C.Fits φ d (c • w)) : C.Fits φ d w := by
  simpa only [inv_smul_smul₀ hc.ne'] using h.scale c⁻¹ (inv_pos.mpr hc)

theorem eigen_at (h : Realizes K C.z w v) {φ : F →ₐ[K] F} {d : ℕ} (hd : 0 < d)
    (he : C.Fits φ d w) (r : F) (hr : r ≠ 0) : C.value w (φ r) = d * C.value w r := by
  have h0 : C.z 0 ≠ 0 := v.ne_top_iff.mp (by rw [h.first]; exact WithTop.coe_ne_top)
  have h1 : C.z 1 ≠ 0 := v.ne_top_iff.mp (by rw [h.second]; exact WithTop.coe_ne_top)
  have hn : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let V := v.comap φ.toRingHom
  have hv : Realizes K C.z ((d:ℝ) • w) V := by
    refine ⟨fun c hc => ?_,?_,?_,scale_injective h.indep hn⟩
    · change v (φ (algebraMap K F c)) = 0
      rw [φ.commutes,h.trivial _ hc]
    · change v (φ (C.z 0)) = _
      rw [eval_value h _ ((map_ne_zero_iff φ φ.injective).mpr h0),he.1]
      rfl
    · change v (φ (C.z 1)) = _
      rw [eval_value h _ ((map_ne_zero_iff φ φ.injective).mpr h1),he.2]
      rfl
  have hh : v (φ r) = ↑(C.value ((d:ℝ) • w) r) := eval_value hv r hr
  rw [eval_value h _ ((map_ne_zero_iff φ φ.injective).mpr hr),scale_value _ _ _ _ hn] at hh
  exact WithTop.coe_inj.mp hh

end Chart

end DML.Eigen
