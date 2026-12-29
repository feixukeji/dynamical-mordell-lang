module

public import EquationElimination

/-! Bounded-height equations from algebraic samples. The bound is
independent of the fields of definition and of the number of rows.
Northcott is only applied to the final ground-field coefficients. -/
@[expose] public noncomputable section
namespace DML.Equations
open OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {ι : Type} {n : ℕ}

theorem bound_first {A : ι → Fin (n+1) → F} (p : ι) {v : Fin n → F}
    {B C : ℝ} (ha : ∀ i j, height (A i j) ≤ B) (hv : ∀ j, height (v j) ≤ C) :
    height (first A p v) ≤ Real.log n + n * (C+B) + B := by
  unfold first
  refine (height_div_le _ _).trans (add_le_add ?_ (ha p 0))
  rw [height_neg]
  refine (height_sum_le _ _).trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  apply add_le_add le_rfl
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (height_mul_le (v i) (A p i.succ)).trans (add_le_add (hv i) (ha p _)))
  rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h

theorem bound_eliminate {A : ι → Fin (n+1) → F} (p : ι)
    {B : ℝ} (ha : ∀ i j, height (A i j) ≤ B) (i : ι) (j : Fin n) :
    height (eliminate A p i j) ≤ Real.log 2 + (B + (B+B+B)) := by
  unfold eliminate
  refine (height_sub_le _ _).trans (add_le_add le_rfl (add_le_add (ha i _) ?_))
  exact (height_mul_le _ _).trans (add_le_add
    ((height_div_le _ _).trans (add_le_add (ha i _) (ha p _))) (ha p _))

variable {K : Type} [Field K] [CharZero K] (σ : K →+* F)

include σ in
theorem small_relation (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, ∀ {I J : Type} (A : I → Fin n → K) (Y : J → Fin n → F),
      (∀ i j, height (Y i j) ≤ B) →
      (∀ v, Solves (liftRows σ A) v ↔ Solves Y v) →
      (∃ v, v ≠ 0 ∧ Solves Y v) →
      ∃ c : Fin n → K, c ≠ 0 ∧ Solves Y (σ ∘ c) ∧ ∀ j, height (c j) ≤ C := by
  induction n generalizing B with
  | zero =>
    exact ⟨0,fun _ _ _ _ ⟨_,hne,_⟩ => (hne (Subsingleton.elim _ _)).elim⟩
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih (Real.log 2 + (B + (B+B+B)))
    let D := Real.log n + n * (C+B) + B
    refine ⟨max 0 (max C D),?_⟩
    intro I J A Y hY he hdep
    by_cases hf : ∀ i, Y i 0 = 0
    · refine ⟨extend 1 0,fun h => one_ne_zero (show (1:K) = 0 from congrFun h 0),?_,?_⟩
      · rw [lift_extend,map_one,show σ ∘ (0 : Fin n → K) = 0 by ext; simp]
        exact (free_column Y).mpr hf
      · intro j
        rw [← height_map σ]
        cases j using Fin.cases <;> simp [extend]
    obtain ⟨q,hq⟩ := not_forall.mp hf
    obtain ⟨p,hp⟩ := not_forall.mp (show ¬ ∀ i, liftRows σ A i 0 = 0 from
      fun h => hf ((free_column Y).mp ((he _).mp ((free_column _).mpr h))))
    have same (v) : Solves (liftRows σ (eliminate A p)) v ↔ Solves (eliminate Y q) v := by
      rw [lift_eliminate,eliminate_iff _ _ hp,eliminate_iff _ _ hq]
      exact exists_congr fun _ => he _
    obtain ⟨v,hv,hsol⟩ := hdep
    obtain ⟨c,hn,hc,hb⟩ := hC (eliminate A p) (eliminate Y q) (bound_eliminate q hY)
      same (eliminate_nonzero Y q hq v hv hsol)
    let x := first A p c
    have hrow : Solves Y (extend (σ x) (σ ∘ c)) := by
      apply (he _).mp
      apply (row_iff _ p hp _ _).mpr
      exact ⟨lift_first σ A p c,by rw [← lift_eliminate]; exact (same _).mpr hc⟩
    have hx : height x ≤ D := by
      rw [← height_map σ,((row_iff Y q hq _ _).mp hrow).1]
      exact bound_first q hY (fun j => by rw [Function.comp_apply,height_map]; exact hb j)
    refine ⟨extend x c,?_,by rwa [lift_extend],?_⟩
    · intro h
      exact hn (funext fun j => show c j = 0 from congrFun h j.succ)
    · intro j
      cases j using Fin.cases with
      | zero => exact hx.trans ((le_max_right _ _).trans (le_max_right _ _))
      | succ j => exact (hb j).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem finite_height {K : Type} [Field K] [NumberField K] (C : ℝ) : {a : K | height a ≤ C}.Finite := by
  refine (NumberField.finite_setOfPred_logHeight₁_le K (C * Module.finrank ℚ K)).subset ?_
  intro a (ha : height a ≤ C)
  rw [height_eq] at ha
  exact (div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)).mp ha

end DML.Equations
