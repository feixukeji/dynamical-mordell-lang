module

public import WeightChart
public import WeightApprox

/-! Evaluate a rational function by the difference of two finite
minima. The formula agrees with every valuation with independent
coordinate weights. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

namespace Chart

variable (C : Chart K F)

theorem present (r : F) : ∃ A B : Poly K, A ≠ 0 ∧ B ≠ 0 ∧
    (r ≠ 0 → r = aeval C.z A / aeval C.z B) := by
  by_cases h : r = 0
  · exact ⟨1,1,one_ne_zero,one_ne_zero,fun hn => (hn h).elim⟩
  obtain ⟨A,B,e⟩ := C.gen r
  refine ⟨A,B,?_,?_,fun _ => e⟩
  · rintro rfl
    exact h (by simpa using e)
  · rintro rfl
    exact h (by simpa using e)

def num (r : F) := (C.present r).choose
def den (r : F) := (C.present r).choose_spec.choose

theorem num_ne (r : F) : C.num r ≠ 0 := (C.present r).choose_spec.choose_spec.1
theorem den_ne (r : F) : C.den r ≠ 0 := (C.present r).choose_spec.choose_spec.2.1

theorem rep (r : F) (h : r ≠ 0) :
    r = aeval C.z (C.num r) / aeval C.z (C.den r) :=
  (C.present r).choose_spec.choose_spec.2.2 h

def value (w : ℝ × ℝ) (r : F) : ℝ :=
  weight w (C.num r) (C.num_ne r) - weight w (C.den r) (C.den_ne r)

variable {C} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}

theorem eval_value (h : Realizes K C.z w v) (r : F) (hr : r ≠ 0) :
    v r = ↑(C.value w r) := by
  have he (A : Poly K) (ha : A ≠ 0) : v (aeval C.z A) = ↑(weight w A ha) :=
    monomial_values v h.trivial _ w h.first h.second h.indep A ha
  calc
    _ = v (aeval C.z (C.num r) / aeval C.z (C.den r)) := congrArg v (C.rep r hr)
    _ = _ := by
      rw [v.map_div,he _ (C.num_ne r),he _ (C.den_ne r)]
      rfl

theorem value_coordinates (h : Realizes K C.z w v) :
    C.value w (C.z 0) = w.1 ∧ C.value w (C.z 1) = w.2 := by
  have h₀ := v.ne_top_iff.mp (show v (C.z 0) ≠ ⊤ by rw [h.first]; exact WithTop.coe_ne_top)
  have h₁ := v.ne_top_iff.mp (show v (C.z 1) ≠ ⊤ by rw [h.second]; exact WithTop.coe_ne_top)
  exact ⟨WithTop.coe_inj.mp ((eval_value h _ h₀).symm.trans h.first),
    WithTop.coe_inj.mp ((eval_value h _ h₁).symm.trans h.second)⟩

end Chart

end DML.Eigen
