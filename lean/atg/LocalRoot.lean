module

public import LocalBudgets

/-! Transfer a fixed monic equation to the algebraic samples, then apply
the local Cauchy bound at every archimedean and nonarchimedean embedding. -/
@[expose] public noncomputable section
namespace DML.Specialization.Geometric
open Set Filter Polynomial OAI.NumberTheory.Transcendence.Arith Emb Real

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [CharZero L]
    (g : Geometric K E L) {n d : ℕ}

theorem pow (x : E) (m : ℕ) : ∀ᶠ i in g.large, g.e i (x^m) = g.e i x ^ m := by
  induction m with
  | zero => simpa using g.one
  | succ m ih =>
    filter_upwards [ih,g.mul (x^m) x] with i hi he
    rw [pow_succ,he,hi,pow_succ]

theorem specialize_root {x : E} {a : Fin (d+1) → E}
    (ha : a (Fin.last d) = 1) (he : ∑ j, a j * x^j.val = 0) :
    ∀ᶠ i in g.large, let p := form (g.e i ∘ a)
                    p.Monic ∧ p.IsRoot (g.e i x) := by
  have h (j : Fin (d+1)) : ∀ᶠ i in g.large, g.e i (a j * x^j.val) =
      g.e i (a j) * g.e i x ^ j.val := by
    filter_upwards [g.mul (a j) (x^j.val),g.pow x j.val] with i hi hp
    rw [hi,hp]
  filter_upwards [g.sum Finset.univ (fun j => a j * x^j.val),
    eventually_all.mpr h,g.zero,g.one] with i hs hi hz ho
  have hc : (form (g.e i ∘ a)).coeff d = 1 :=
    (form_coeff _ (Fin.last d)).trans (by rw [Function.comp_apply,ha,ho])
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (form_degree (g.e i ∘ a))
    (hc.trans_ne one_ne_zero)
  change (form _).leadingCoeff = 1 ∧ (form _).eval _ = 0
  rw [← coeff_natDegree,hd,form_eval]
  exact ⟨hc, (Finset.sum_congr rfl (fun j _ => (hi j).symm)).trans
    (hs.symm.trans (by rw [he,hz]))⟩

variable [Algebra.IsAlgebraic ℚ L]

theorem local_root {x : E} {a : Fin (d+1) → E} {u : Fin n → E} {C : Fin (d+1) → ℝ}
    (ha : a (Fin.last d) = 1) (he : ∑ j, a j * x^j.val = 0)
    (hc : ∀ j, g.Local u (a j) (C j)) : g.Local u x (log 2 + ∑ j, C j) := by
  unfold Local at *
  filter_upwards [g.specialize_root ha he,eventually_all.mpr hc] with i hi h
  choose b hb hm using h
  obtain ⟨hp,hr⟩ := hi
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [add_mul,Finset.sum_mul]
  refine ⟨_,((budget_arch hl).mono (le_mul_of_one_le_right hl (g.one_le i))).add
    (Budget.sum (fun j _ => hb j)),fun v hv => v.abv_root_le hp.ne_zero hr ?_⟩
  intro j
  rw [hp.leadingCoeff,map_one,mul_one]
  by_cases hj : j < d+1
  · let k : Fin (d+1) := ⟨j,hj⟩
    rw [show j = k.val from rfl,form_coeff]
    exact (hm k v hv).trans (exp_le_exp.mpr (Finset.single_le_sum
      (fun l _ => (hb l).nonneg v) (Finset.mem_univ k)))
  rw [coeff_eq_zero_of_natDegree_lt
    ((form_degree _).trans_lt (by omega : d < j)),map_zero]
  exact (exp_pos _).le

end DML.Specialization.Geometric
