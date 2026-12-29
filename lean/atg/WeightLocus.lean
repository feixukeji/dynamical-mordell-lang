module

public import MonomialValues
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Lattice

@[expose] public noncomputable section
namespace DML.Eigen
open Filter Set
open scoped Topology

private theorem wt_continuous (i : Fin 2 →₀ ℕ) : Continuous (fun w => wt w i) := by
  exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

theorem weight_continuous {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0) :
    Continuous (fun w => weight w P hP) := by
  unfold weight
  have h := Continuous.finset_inf' (MvPolynomial.support_nonempty.mpr hP)
    (fun i _ => wt_continuous i)
  convert h using 1
  funext w
  rw [Finset.inf'_apply]

theorem weight_local {K : Type} [Field K] {w : ℝ × ℝ} (hw : Function.Injective (wt w))
    (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0) :
    ∃ i ∈ P.support, ∀ᶠ u in 𝓝 w, weight u P hP = wt u i := by
  classical
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hP) (wt w)
  refine ⟨i,hi,?_⟩
  have h : ∀ᶠ u in 𝓝 w, ∀ j ∈ P.support, wt u i ≤ wt u j := by
    apply (Filter.eventually_all_finset P.support).mpr
    intro j hj
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall fun _ => le_rfl
    have hlt : wt w i < wt w j := lt_of_le_of_ne
      (he ▸ Finset.inf'_le (wt w) hj) (fun h => hij (hw h))
    exact ((wt_continuous i).continuousAt.eventually_lt
      (wt_continuous j).continuousAt hlt).mono fun _ h => h.le
  filter_upwards [h] with u hu
  exact le_antisymm (Finset.inf'_le (wt u) hi) (Finset.le_inf' _ _ hu)

theorem weight_scale {K : Type} [Field K] (w : ℝ × ℝ) (c : ℝ) (hc : 0 < c)
    (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0) :
    weight (c • w) P hP = c * weight w P hP := by
  classical
  have he (i : Fin 2 →₀ ℕ) : wt (c • w) i = c * wt w i := by
    simp only [wt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  obtain ⟨i,hi,he'⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hP) (wt w)
  unfold weight
  apply le_antisymm
  · rw [he', ← he]
    exact Finset.inf'_le _ hi
  · apply Finset.le_inf'
    intro j hj
    rw [he]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) hc.le

end DML.Eigen
