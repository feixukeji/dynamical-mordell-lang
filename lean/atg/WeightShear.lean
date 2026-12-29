module

public import WeightOpen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! To approach an integral pair of weights use the monomial
substitutions (X,Y) ↦ (X^(mN) Y, X^(nN)). Independence survives for
each N, so the evaluations extend to the whole rational function field. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def shear (w : ℝ × ℝ) (m n i : ℕ) : ℝ × ℝ :=
  (w.1 * ((m : ℝ) * (i+1)) + w.2, w.1 * ((n : ℝ) * (i+1)))

def scale (w : ℝ × ℝ) (i : ℕ) : ℝ := (w.1 * (i+1))⁻¹

theorem scale_pos {w : ℝ × ℝ} (hw : 0 < w.1) (i : ℕ) : 0 < scale w i := by
  unfold scale
  positivity

theorem shear_tendsto {w : ℝ × ℝ} (ha : 0 < w.1) (hb : 0 < w.2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun i => scale w i • shear w m n i) atTop (𝓝 ((m:ℝ),(n:ℝ))) := by
  simpa only [scale,shear,Prod.smul_mk,smul_eq_mul,mul_comm] using
    normalized_weights_tendsto ha hb m n hm hn

theorem shear_independent {w : ℝ × ℝ} (hw : Injective (wt w))
    (m n i : ℕ) (hn : 0 < n) : Injective (wt (shear w m n i)) := by
  let e (k : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 ((m*k 0 + n*k 1)*(i+1)) + Finsupp.single 1 (k 0)
  have h (k) : wt w (e k) = wt (shear w m n i) k := by
    simp [e,wt,shear]
    ring
  intro a b he
  have hh := hw ((h a).trans (he.trans (h b).symm))
  have h₀ := DFunLike.congr_fun hh 1
  have h₁ := DFunLike.congr_fun hh 0
  simp [e] at h₀ h₁
  rw [h₀] at h₁
  have eq : a 1 = b 1 := Nat.eq_of_mul_eq_mul_left hn
    (Nat.add_left_cancel h₁)
  ext k
  fin_cases k
  · exact h₀
  · exact eq

namespace Chart

variable {C : Chart K F} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}

theorem realize_shear (h : Realizes K C.z w v) (m n i : ℕ) (hn : 0 < n) :
    ∃ V : AddValuation F (WithTop ℝ), Realizes K C.z (shear w m n i) V := by
  let z : Fin 2 → F := ![C.z 0 ^ (m*(i+1)) * C.z 1,C.z 0 ^ (n*(i+1))]
  apply C.realize (v := v) (z := z)
  refine ⟨h.trivial,?_,?_,shear_independent h.indep m n i hn⟩
  · change v (C.z 0 ^ (m*(i+1)) * C.z 1) = _
    rw [v.map_mul,v.map_pow,h.first,h.second,← WithTop.coe_nsmul,← WithTop.coe_add]
    congr 1
    simp only [shear,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  · change v (C.z 0 ^ (n*(i+1))) = _
    rw [v.map_pow,h.first,← WithTop.coe_nsmul]
    congr 1
    simp only [shear,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

end Chart

end DML.Eigen
