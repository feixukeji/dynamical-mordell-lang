module

public import WeightedRelation

/-! Recovering both normalized coefficient vectors from 2d+1 values, with
a bound that is linear in the sample height. -/
@[expose] public noncomputable section
namespace DML.Specialization
open Polynomial Equations OAI.NumberTheory.Transcendence.Arith

variable {L : Type} [Field L] {n : ℕ}

def form (v : Fin (n+1) → L) : L[X] :=
  ∑ i, C (v i) * X^(i.val)

theorem form_degree (v : Fin (n+1) → L) : (form v).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

theorem form_coeff (v : Fin (n+1) → L) (i : Fin (n+1)) : (form v).coeff i.val = v i := by
  rw [form,finsetSum_coeff]
  simp [Fin.val_inj]

theorem form_eval (v : Fin (n+1) → L) (t : L) :
    (form v).eval t = ∑ i, v i * t^i.val := by
  rw [form,eval_finsetSum]
  simp

def sampleRow (n : ℕ) (t y : L) : Fin (n+1+(n+1)) → L :=
  Fin.append (fun i => t^i.val) (fun j => -(t^j.val * y))

theorem sample_equation (v : Fin (n+1+(n+1)) → L) (t y : L) :
    (∑ i, v i * sampleRow n t y i) = 0 ↔
    (form (v ∘ Fin.castAdd (n+1))).eval t =
      (form (v ∘ Fin.natAdd (n+1))).eval t * y := by
  rw [Fin.sum_univ_add,form_eval,form_eval,Finset.sum_mul]
  simp only [sampleRow,Fin.append_left,Fin.append_right,Function.comp_apply,
    mul_neg,← mul_assoc,Finset.sum_neg_distrib,← sub_eq_add_neg,sub_eq_zero]

theorem proportional {P Q a b : L[X]} (hc : IsCoprime P Q) (hq : Q ≠ 0)
    (ha : a.natDegree ≤ max P.natDegree Q.natDegree)
    (hb : b.natDegree ≤ max P.natDegree Q.natDegree)
    (he : a * Q = P * b) (hn : ¬ (a = 0 ∧ b = 0)) :
    ∃ z : L, z ≠ 0 ∧ a = P * C z ∧ b = Q * C z := by
  obtain ⟨r,hr⟩ := hc.symm.dvd_of_dvd_mul_left
    (show Q ∣ P * b from ⟨a,he.symm.trans (mul_comm ..)⟩)
  have ht : a = P * r := mul_right_cancel₀ hq (he.trans (by rw [hr]; ring))
  have hn' : r ≠ 0 := fun h => hn ⟨by rw [ht,h,mul_zero], by rw [hr,h,mul_zero]⟩
  rw [hr,natDegree_mul hq hn'] at hb
  have hd : r.natDegree = 0 := by
    by_cases hp : P = 0
    · rw [hp,natDegree_zero] at hb
      omega
    rw [ht,natDegree_mul hp hn'] at ha
    omega
  have h := eq_C_of_natDegree_eq_zero hd
  exact ⟨r.coeff 0,fun hz => hn' (h.trans (by rw [hz,map_zero])),
    ht.trans (congrArg (P * ·) h),hr.trans (congrArg (Q * ·) h)⟩

theorem sample_kernel {P Q : L[X]} (hc : IsCoprime P Q) (hq : Q ≠ 0)
    (hd : n = max P.natDegree Q.natDegree) {t : Fin (n+n+1) → L} (hi : Function.Injective t)
    (ht : ∀ i, Q.eval (t i) ≠ 0) (v : Fin (n+1+(n+1)) → L) (hv : v ≠ 0)
    (hs : Solves (fun i => sampleRow n (t i) (P.eval (t i) / Q.eval (t i))) v) :
    ∃ z : L, z ≠ 0 ∧ ∀ i : Fin (n+1),
      v (Fin.castAdd (n+1) i) = P.coeff i.val * z ∧
      v (Fin.natAdd (n+1) i) = Q.coeff i.val * z := by
  let a := form (v ∘ Fin.castAdd (n+1))
  let b := form (v ∘ Fin.natAdd (n+1))
  have ha : a.natDegree ≤ n := form_degree _
  have hb : b.natDegree ≤ n := form_degree _
  have he : a * Q = P * b := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ hi ?_ ?_
    · intro i
      have h : a.eval (t i) = b.eval (t i) * (P.eval (t i) / Q.eval (t i)) :=
        (sample_equation v _ _).mp (hs i)
      rw [eval_mul,eval_mul,h,mul_assoc,div_mul_cancel₀ _ (ht i),mul_comm]
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (natDegree_mul_le.trans (by omega))
        (natDegree_mul_le.trans (by omega)))
  have hn : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨h,k⟩
    unfold a at h
    unfold b at k
    apply hv
    funext i
    cases i using Fin.addCases with
    | left j =>
      change (v ∘ Fin.castAdd (n+1)) j = 0
      rw [← form_coeff (v ∘ Fin.castAdd (n+1)) j,h,coeff_zero]
    | right j =>
      change (v ∘ Fin.natAdd (n+1)) j = 0
      rw [← form_coeff (v ∘ Fin.natAdd (n+1)) j,k,coeff_zero]
  obtain ⟨z,hz,h,k⟩ := proportional hc hq (ha.trans_eq hd) (hb.trans_eq hd) he hn
  unfold a at h
  unfold b at k
  refine ⟨z,hz,fun i => ⟨?_,?_⟩⟩
  · exact (form_coeff (v ∘ Fin.castAdd (n+1)) i).symm.trans (by rw [h,coeff_mul_C])
  · exact (form_coeff (v ∘ Fin.natAdd (n+1)) i).symm.trans (by rw [k,coeff_mul_C])

end DML.Specialization
