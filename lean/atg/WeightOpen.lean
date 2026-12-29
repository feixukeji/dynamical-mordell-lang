module

public import RationalWeight
public import WeightLocus
import Mathlib.Tactic.Ring

/-! The four polynomials giving the coordinate pullbacks select an
open cone on which both value equalities persist. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem wt_add (w : ℝ × ℝ) (i j : Fin 2 →₀ ℕ) :
    wt w (i+j) = wt w i + wt w j := by
  simp only [wt,Finsupp.add_apply,Nat.cast_add]
  ring

theorem wt_scale (w : ℝ × ℝ) (c : ℝ) (i : Fin 2 →₀ ℕ) :
    wt (c • w) i = c * wt w i := by
  simp only [wt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem scale_injective {w : ℝ × ℝ} (hw : Injective (wt w)) {c : ℝ} (hc : 0 < c) :
    Injective (wt (c • w)) := by
  intro i j he
  rw [wt_scale,wt_scale] at he
  exact hw (mul_left_cancel₀ hc.ne' he)

namespace Chart

variable {C : Chart K F} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}

theorem continuous_value (C : Chart K F) (r : F) : Continuous (fun w => C.value w r) :=
  (weight_continuous _ (C.num_ne r)).sub (weight_continuous _ (C.den_ne r))

theorem scale_value (C : Chart K F) (w : ℝ × ℝ) (r : F) (c : ℝ) (hc : 0 < c) :
    C.value (c • w) r = c * C.value w r := by
  rw [value,weight_scale w c hc,weight_scale w c hc,value,mul_sub]

theorem local_value (C : Chart K F) (hw : Injective (wt w)) (r : F)
    (e : Fin 2 →₀ ℕ) (h : C.value w r = wt w e) :
    ∀ᶠ u in 𝓝 w, C.value u r = wt u e := by
  obtain ⟨i,_,hi⟩ := weight_local hw _ (C.num_ne r)
  obtain ⟨j,_,hj⟩ := weight_local hw _ (C.den_ne r)
  have eq : i = e + j := by
    apply hw
    rw [value,hi.self_of_nhds,hj.self_of_nhds] at h
    rw [wt_add,sub_eq_iff_eq_add.mp h]
  filter_upwards [hi,hj] with u hui huj
  rw [value,hui,huj,eq,wt_add,add_sub_cancel_right]

def Fits (C : Chart K F) (φ : F →ₐ[K] F) (d : ℕ) (w : ℝ × ℝ) : Prop :=
  C.value w (φ (C.z 0)) = d * w.1 ∧ C.value w (φ (C.z 1)) = d * w.2

theorem fits_near (h : Realizes K C.z w v) (φ : F →ₐ[K] F) (d : ℕ)
    (he : ∀ i, v (φ (C.z i)) = d • v (C.z i)) :
    ∀ᶠ u in 𝓝 w, C.Fits φ d u := by
  have eq (i : Fin 2) (hi : C.z i ≠ 0) : C.value w (φ (C.z i)) = d • C.value w (C.z i) := by
    apply WithTop.coe_inj.mp
    rw [← eval_value h (φ (C.z i)) ((map_ne_zero_iff φ φ.injective).mpr hi),he,
      WithTop.coe_nsmul,← eval_value h _ hi]
  have eq₀ := eq 0 (v.ne_top_iff.mp (by rw [h.first]; exact WithTop.coe_ne_top))
  have eq₁ := eq 1 (v.ne_top_iff.mp (by rw [h.second]; exact WithTop.coe_ne_top))
  rw [(value_coordinates h).1,nsmul_eq_mul] at eq₀
  rw [(value_coordinates h).2,nsmul_eq_mul] at eq₁
  have h₀ (u : ℝ × ℝ) : wt u (Finsupp.single 0 d) = d * u.1 := by simp [wt]
  have h₁ (u : ℝ × ℝ) : wt u (Finsupp.single 1 d) = d * u.2 := by simp [wt]
  filter_upwards [C.local_value h.indep _ _ (eq₀.trans (h₀ w).symm),
    C.local_value h.indep _ _ (eq₁.trans (h₁ w).symm)] with u hu hv
  exact ⟨hu.trans (h₀ u),hv.trans (h₁ u)⟩

end Chart

end DML.Eigen
