module

public import OrderCost
public import PointTower

/-! The valuation filtration on a plane chart costs at least
N²/(2β) independent linear conditions. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
variable {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A)

namespace PointTower

include E S

theorem nonnegative : 0 ≤ V a ∧ 0 ≤ V b := by
  have hc (c : K) : 0 ≤ V (algebraMap K F c) := by
    by_cases h : c = 0
    · simp [h]
    exact (E.trivial _ h).ge
  induction S with
  | stop => exact ⟨E.parameter_value.ge,by rw [E.hy]; decide⟩
  | @left u w _ _ _ c _ _ _ ih =>
    exact ⟨ih.1,by rw [V.map_mul]; exact add_nonneg ih.1 ((le_min ih.2 (hc c)).trans (V.map_add ..))⟩
  | @right u w _ _ _ c _ _ _ ih =>
    exact ⟨by rw [V.map_mul]; exact add_nonneg ((le_min ih.1 (hc c)).trans (V.map_add ..)) ih.2,ih.2⟩

theorem cost : OrderCost K V ![a,b] β := by
  have hc (c : K) : 0 ≤ V (algebraMap K F c) := by
    by_cases h : c = 0
    · simp [h]
    exact (E.trivial _ h).ge
  induction S with
  | stop => exact E.stop_cost
  | @left u w B A l c hp hl tail ih =>
    let g : Fin 2 → Polynomial (Polynomial K) :=
      ![Polynomial.X,Polynomial.C (Polynomial.X - Polynomial.C c)]
    have ht : 0 ≤ V (w + algebraMap K F c) :=
      (le_min (tail.nonnegative E).2 (hc c)).trans (V.map_add ..)
    apply order_cost_step E.trivial hp hl ht 0 _ g _ ih
    · intro j
      fin_cases j <;> simp [evaluateChart,jetSub]
      exact mul_comm ..
    · intro j
      fin_cases j <;> simp [evaluateChart,g]
  | @right u w B A l c hp hl tail ih =>
    let g : Fin 2 → Polynomial (Polynomial K) :=
      ![Polynomial.C (Polynomial.X - Polynomial.C c),Polynomial.X]
    have ht : 0 ≤ V (u + algebraMap K F c) :=
      (le_min (tail.nonnegative E).1 (hc c)).trans (V.map_add ..)
    apply order_cost_step E.trivial hp hl ht 1 _ g _ ih
    · intro j
      fin_cases j <;> simp [evaluateChart,jetSub]
    · intro j
      fin_cases j <;> simp [evaluateChart,g]

end PointTower

end DML.Eigen
