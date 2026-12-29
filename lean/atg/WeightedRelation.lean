module

public import ProjectiveEquations

/-! A height bound uniform in a varying specialization weight. The constant
depends only on the column count, including when the ground field varies. -/
@[expose] public noncomputable section
namespace DML.Equations
open OAI.NumberTheory.Transcendence.Arith

theorem weighted_relation (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L I : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
      (A : I → Fin n → L) (w : ℝ), 1 ≤ w →
      (∀ i j, height (A i j) ≤ w) → (∃ c, c ≠ 0 ∧ Solves A c) →
        ∃ c, c ≠ 0 ∧ Solves A c ∧ ∀ j, height (c j) ≤ C * w := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ ⟨_,hne,_⟩ => (hne (Subsingleton.elim _ _)).elim⟩
  | succ n ih =>
    obtain ⟨C,hC,ih⟩ := ih
    let E := Real.log 2 + 4
    let D := Real.log n + n * (C * E + 1) + 1
    have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have he : 1 ≤ E := by unfold E; linarith
    refine ⟨max 0 (max (C*E) D),le_max_left ..,?_⟩
    intro L I _ _ _ A w hw ha hs
    have hw' : 0 ≤ w := le_trans zero_le_one hw
    have nonneg := mul_nonneg (le_max_left (0:ℝ) (max (C*E) D)) hw'
    by_cases hf : ∀ i, A i 0 = 0
    · refine ⟨extend 1 0,fun h => one_ne_zero (show (1:L) = 0 from congrFun h 0),
        (free_column _).mpr hf,?_⟩
      intro j
      cases j using Fin.cases <;> simpa [extend] using nonneg
    obtain ⟨p,hp⟩ := not_forall.mp hf
    have hew : 1 ≤ E*w := one_le_mul_of_one_le_of_one_le he hw
    have hb (i j) : height (eliminate A p i j) ≤ E*w := by
      refine (bound_eliminate p ha i j).trans ?_
      unfold E
      linarith [mul_le_mul_of_nonneg_left hw hl]
    obtain ⟨v,hv,hsol⟩ := hs
    obtain ⟨c,hn,hc,hbound⟩ := ih (eliminate A p) _ hew hb (eliminate_nonzero A p hp v hv hsol)
    have hx : height (first A p c) ≤ D * w := by
      refine (bound_first p ha hbound).trans ?_
      unfold D
      linarith [mul_le_mul_of_nonneg_left hw (Real.log_natCast_nonneg n)]
    refine ⟨extend (first A p c) c,?_,(row_iff _ _ hp _ _).mpr ⟨rfl,hc⟩,?_⟩
    · intro h
      exact hn (funext fun j => show c j = 0 from congrFun h j.succ)
    · intro j
      cases j using Fin.cases with
      | zero => exact hx.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) hw')
      | succ j =>
        rw [← mul_assoc] at hbound
        exact (hbound j).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) hw')

end DML.Equations
