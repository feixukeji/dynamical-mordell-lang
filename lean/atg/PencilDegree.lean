module

public import PencilHeight

/-! The leading slope of an eventual specialization bound controls the degree,
regardless of the exceptional set and additive constant. -/
@[expose] public noncomputable section
namespace DML.Specialization
open Polynomial Set Filter OAI.NumberTheory.Transcendence.Arith

variable {L : Type} [Field L] [CharZero L]

omit [CharZero L] in
theorem eval_ne_zero {Q : L[X]} (hQ : Q ≠ 0) :
    ∀ᶠ t in cofinite, Q.eval t ≠ 0 := by
  exact eventually_cofinite.mpr ((finite_setOfPred_isRoot hQ).subset
    (fun _ h => not_not.mp h))

theorem high_sample {p : L → Prop} (h : ∀ᶠ t in cofinite, p t) (B : ℝ) :
    ∃ t : L, p t ∧ B < height t := by
  have hi := (algebraMap ℚ L).injective
  have hf := (eventually_cofinite.mp h).preimage hi.injOn
  obtain ⟨x,hx⟩ := (hf.union (Equations.finite_height B)).exists_notMem
  refine ⟨algebraMap ℚ L x,not_not.mp (fun hn => hx (Or.inl hn)),?_⟩
  rw [height_map]
  exact lt_of_not_ge (fun hh => hx (Or.inr hh))

variable [Algebra.IsAlgebraic ℚ L]

theorem pencil_degree {P Q : L[X]} (hc : IsCoprime P Q) (hq : Q ≠ 0)
    {A B : ℝ}
    (h : ∀ᶠ t in cofinite, height (P.eval t / Q.eval t) ≤ A * height t + B) :
    (max P.natDegree Q.natDegree : ℕ) ≤ A := by
  by_contra! bad
  obtain ⟨C,hC⟩ := growth_lower hc
  obtain ⟨t,⟨ht,ht'⟩,hh⟩ := high_sample (h.and (eval_ne_zero hq))
    ((B+C) / ((max P.natDegree Q.natDegree : ℕ) - A))
  have hh' := (div_lt_iff₀ (sub_pos.mpr bad)).mp hh
  nlinarith [hC t ht']

theorem low_samples (L : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    [IsAlgClosed L] : {t : L | height t ≤ 1}.Infinite := by
  obtain ⟨x,_,hx⟩ := high_sample (L := L) (p := fun _ => True) (Eventually.of_forall fun _ => trivial) 0
  obtain ⟨k,hk⟩ := exists_nat_gt (height x)
  choose f hf using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq x
    (show 0 < k + n + 1 by omega)
  have he (n : ℕ) : ((k+n+1 : ℕ) : ℝ) * height (f n) = height x := by
    rw [← height_pow,hf]
  have hi : Function.Injective f := by
    intro i j e
    have a := he i
    rw [e] at a
    have b := he j
    have hn : height (f j) ≠ 0 := fun h => by rw [h,mul_zero] at b; exact hx.ne b
    have eq := mul_right_cancel₀ hn (a.trans b.symm)
    exact Nat.add_left_cancel (Nat.add_right_cancel (Nat.cast_injective (R := ℝ) eq))
  refine (infinite_range_of_injective hi).mono ?_
  rintro _ ⟨i,rfl⟩
  change height (f i) ≤ 1
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (↑(k+i+1) : ℝ) by positivity)
  rw [he,mul_one]
  push_cast
  linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

end DML.Specialization
