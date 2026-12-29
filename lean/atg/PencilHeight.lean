module

public import PencilBezout

/-! Joint height of a linear fractional expression evaluated at two elements.
Keeping the two output coordinates together avoids multiplying the slope. -/
@[expose] public noncomputable section
namespace DML.Specialization
open Polynomial Set OAI.NumberTheory.Transcendence.Arith
open Emb Real

variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

theorem linear_evaluation (n : ℕ) (a b : Bool → L[X])
    (ha : ∀ i, (a i).natDegree ≤ n) (hb : ∀ i, (b i).natDegree ≤ n) :
    ∃ C : ℝ, ∀ t u : L, affineHeight (fun i => (a i).eval t * u + (b i).eval t) ≤
      n * height t + height u + C := by
  let c : Bool × Bool × Fin (n+1) → L := fun p =>
    ((if p.1 then a else b) p.2.1).coeff p.2.2
  have hc := finite_range c
  let m := (Finset.range (n+1)).card
  refine ⟨log 2 + log m + affineHeight c,?_⟩
  intro t u
  have ht := finite_range (fun _ : Unit => t)
  have hu := finite_range (fun _ : Unit => u)
  have H := (budget_arch (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).add
    (((budget_arch (log_natCast_nonneg m)).add
      ((budget_logsAff hc).add ((budget_logsAff ht).mul (Nat.cast_nonneg n)))).add
        (budget_logsAff hu))
  refine le_trans (H.aff ?_) (by unfold height; linarith)
  intro v i
  have he (s : Bool) :
      v.abv (((if s then a else b) i).eval t) ≤ exp (v.arch (log m) +
        (v.logsAff c + n * v.logsAff (fun _ : Unit => t))) := by
    have hd : ((if s then a else b) i).natDegree < n+1 := by
      split <;> exact Nat.lt_succ_of_le (by first | exact ha i | exact hb i)
    rw [eval_eq_sum_range' hd]
    refine v.abv_sum_le fun j hj => v.abv_mul_le
      (v.abv_le_exp_logsAff hc (s,i,⟨j,Finset.mem_range.mp hj⟩)) ?_
    exact (v.abv_pow_le (v.abv_le_exp_logsAff ht ()) j).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (v.logsAff_nonneg ht)))
  exact v.abv_add_le (v.abv_mul_le (he true) (v.abv_le_exp_logsAff hu ()))
    ((he false).trans (exp_le_exp.mpr (le_add_of_nonneg_right (v.logsAff_nonneg hu))))

theorem growth_lower {P Q : L[X]} (hc : IsCoprime P Q) :
    ∃ C : ℝ, ∀ t : L, Q.eval t ≠ 0 →
      (max P.natDegree Q.natDegree : ℕ) * height t ≤ height (P.eval t / Q.eval t) + C := by
  by_cases hz : max P.natDegree Q.natDegree = 0
  · exact ⟨0,fun t _ => by rw [hz,Nat.cast_zero,zero_mul,add_zero]; exact height_nonneg _⟩
  obtain ⟨n,a,b,c,d,e,f,ha,hb,hd,he⟩ := pencil_bezout hc hz
  obtain ⟨C,hC⟩ := linear_evaluation n (fun i => if i then c else a)
    (fun i => if i then d else b) (by rintro (_|_) <;> assumption)
    (by rintro (_|_) <;> assumption)
  refine ⟨C,?_⟩
  intro t ht
  let u := P.eval t / Q.eval t
  let y : Bool → L := fun i => (if i then c else a).eval t * u + (if i then d else b).eval t
  have ey : y false * Q.eval t = 1 := by
    have E := congrArg (eval t) e
    rw [eval_add,eval_mul,eval_mul,eval_one] at E
    change (a.eval t * (P.eval t / Q.eval t) + b.eval t) * Q.eval t = _
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ ht,E]
  have fy : y true * Q.eval t = t^(n+max P.natDegree Q.natDegree) := by
    have E := congrArg (eval t) f
    rw [eval_add,eval_mul,eval_mul,eval_pow,eval_X] at E
    change (c.eval t * (P.eval t / Q.eval t) + d.eval t) * Q.eval t = _
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ ht,E]
  have hn : y false ≠ 0 := left_ne_zero_of_mul_eq_one ey
  have er : y true / y false = t^(n+max P.natDegree Q.natDegree) := by
    rw [← fy,div_eq_iff hn,mul_assoc,mul_comm (Q.eval t),ey,mul_one]
  have h := height_le_affineHeight (finite_range (fun i => y i / y false)) true
  rw [er,height_pow,Nat.cast_add,affineHeight_ratios (finite_range y) hn] at h
  have h' := h.trans ((projectiveHeight_le_affineHeight y).trans (hC t u))
  change _ ≤ height u + C
  linarith

end DML.Specialization
