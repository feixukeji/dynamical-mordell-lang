module

public import PencilInterpolation

/-! A linear interpolation estimate at a full set of distinct conjugates. -/
@[expose] public noncomputable section
namespace DML.Specialization
open Polynomial Equations OAI.NumberTheory.Transcendence.Arith

variable {L : Type} [Field L]

def valueRow (n : ℕ) (t y : L) : Fin (n+1+1) → L :=
  extend (-y) (fun i => t^i.val)

theorem value_kernel {n : ℕ} {p : L[X]} (hp : p.natDegree ≤ n)
    {t : Fin (n+1) → L} (hi : Function.Injective t) (v : Fin (n+1+1) → L) (hv : v ≠ 0)
    (hs : Solves (fun i => valueRow n (t i) (p.eval (t i))) v) :
    v 0 ≠ 0 ∧ ∀ j : Fin (n+1), v j.succ = v 0 * p.coeff j.val := by
  let u := fun j : Fin (n+1) => v j.succ
  have he : form u = C (v 0) * p := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ hi ?_ ?_
    · intro i
      have hh := hs i
      rw [Fin.sum_univ_succ] at hh
      simp only [valueRow,extend,Fin.cons_zero,Fin.cons_succ,mul_neg,neg_add_eq_zero] at hh
      rw [form_eval,eval_mul,eval_C]
      exact hh.symm
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (form_degree _) ((natDegree_C_mul_le ..).trans hp))
  have h (j : Fin (n+1)) : v j.succ = v 0 * p.coeff j.val :=
    (form_coeff u j).symm.trans (by rw [he,coeff_C_mul])
  refine ⟨fun hz => hv ?_,h⟩
  funext i
  cases i using Fin.cases with
  | zero => exact hz
  | succ j => exact (h j).trans (by rw [hz,zero_mul]; rfl)

theorem interpolation_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] {p : L[X]},
      p.natDegree < d → ∀ {t : Fin d → L}, Function.Injective t →
      ∀ {w : ℝ}, 1 ≤ w → (∀ i, height (t i) ≤ w) → (∀ i, height (p.eval (t i)) ≤ w) →
      ∀ j, height (p.coeff j) ≤ C*w := by
  cases d with
  | zero => exact ⟨0,le_rfl,fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n =>
    obtain ⟨C,hC,hrel⟩ := weighted_relation (n+1+1)
    refine ⟨2*C*(n+1),by positivity,?_⟩
    intro L _ _ _ p hp t hi w hw ht he
    let Y := fun i => valueRow n (t i) (p.eval (t i))
    have hw' : 0 ≤ w := zero_le_one.trans hw
    have hW : w ≤ (n+1 : ℝ) * w := le_mul_of_one_le_left hw' (by simp)
    have hY (i j) : height (Y i j) ≤ (n+1 : ℝ) * w := by
      cases j using Fin.cases with
      | zero =>
        change height (-p.eval (t i)) ≤ _
        rw [height_neg]
        exact (he i).trans hW
      | succ j =>
        change height (t i ^ j.val) ≤ _
        rw [height_pow]
        exact mul_le_mul (by exact_mod_cast j.isLt.le) (ht i) (height_nonneg _) (by positivity)
    obtain ⟨v,hv,hs,hb⟩ := hrel Y _ (hw.trans hW) hY (dependent (by omega) Y)
    obtain ⟨hz,h⟩ := value_kernel (Nat.le_of_lt_succ hp) hi v hv hs
    intro j
    by_cases hj : j < n+1
    · let k : Fin (n+1) := ⟨j,hj⟩
      have hh := height_div_le (v k.succ) (v 0)
      have hk : v k.succ = v 0 * p.coeff j := h k
      have H := hh.trans (add_le_add (hb _) (hb _))
      rw [hk,mul_div_cancel_left₀ _ hz] at H
      linarith
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),height_zero]
    positivity

end DML.Specialization
