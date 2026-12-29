module

public import WeightShear
public import WeightAction
public import ValuationLimit

/-! Integral monomial valuations as limits of rescaled substitutions.
Using a single sequence on the entire field proves the valuation laws
and deals with all possible ties in the support of any polynomial. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Filter Function Set
open scoped Topology

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem integral_weight (m n : ℕ) (P : Poly K) (hp : P ≠ 0) :
    ∃ j : ℤ, weight ((m:ℝ),(n:ℝ)) P hp = j := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hp)
    (wt ((m:ℝ),(n:ℝ)))
  refine ⟨(i 0:ℤ) * m + (i 1:ℤ) * n,hi.trans ?_⟩
  simp [wt]

namespace Chart

variable {C : Chart K F} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}

theorem integral_value (C : Chart K F) (m n : ℕ) (r : F) :
    ∃ j : ℤ, C.value ((m:ℝ),(n:ℝ)) r = j := by
  obtain ⟨i,hi⟩ := integral_weight m n _ (C.num_ne r)
  obtain ⟨j,hj⟩ := integral_weight m n _ (C.den_ne r)
  exact ⟨i-j,by rw [value,hi,hj,Int.cast_sub]⟩

theorem shear_limit (ha : 0 < w.1) (hb : 0 < w.2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : ℕ → AddValuation F (WithTop ℝ)) (hv : ∀ i, Realizes K C.z (shear w m n i) (V i))
    (r : F) (hr : r ≠ 0) :
    Tendsto (fun i => scale w i * ((V i r).untopD 0)) atTop
      (𝓝 (C.value ((m:ℝ),(n:ℝ)) r)) := by
  have h := ((C.continuous_value r).tendsto _).comp (shear_tendsto ha hb hm hn)
  apply h.congr'
  filter_upwards with i
  change C.value (scale w i • shear w m n i) r = _
  rw [C.scale_value _ _ _ (scale_pos ha i),eval_value (hv i) r hr,WithTop.untopD_coe]

theorem exists_integral (ha : 0 < w.1) (hb : 0 < w.2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : ℕ → AddValuation F (WithTop ℝ)) (hv : ∀ i, Realizes K C.z (shear w m n i) (V i)) :
    ∃ W : AddValuation F (WithTop ℤ), ∀ r : F, r ≠ 0 →
      ∃ j : ℤ, W r = ↑j ∧ C.value ((m:ℝ),(n:ℝ)) r = j := by
  choose T ht using C.integral_value m n
  obtain ⟨W,hw⟩ := valuation_limit V (scale w) (scale_pos ha) T (fun r hr => by
    rw [← ht]
    exact shear_limit ha hb hm hn V hv r hr)
  exact ⟨W,fun r hr => ⟨T r,hw r hr,ht r⟩⟩

end Chart

end DML.Eigen
