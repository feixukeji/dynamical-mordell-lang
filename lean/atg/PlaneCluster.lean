module

public import WeightChart
public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Ring

/-! Successive polynomial coordinate charts over the chosen point.
A step records an exceptional equation dividing both old parameters
and its value b. The accumulated weights are ∑ b² and ∑ b. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {V : AddValuation F (WithTop ℤ)}

inductive Cluster (K : Type) [Field K] [Algebra K F] (V : AddValuation F (WithTop ℤ)) :
    (Fin 2 → F) → ℕ → ℕ → Prop
  | stop (z : Fin 2 → F) (hn : ∀ i, 0 ≤ V (z i)) : Cluster K V z 0 0
  | step {z w : Fin 2 → F} {β A b : ℕ} (g : Fin 2 → Poly K) (e : Poly K)
      (he : e ≠ 0) (hdiv : ∀ i, e ∣ g i) (hz : ∀ i, aeval w (g i) = z i)
      (hb : V (aeval w e) = ↑(b:ℤ)) (tail : Cluster K V w β A) :
      Cluster K V z (b^2 + β) (b + A)

theorem chart_nonnegative (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)
    {z : Fin 2 → F} (hz : ∀ i, 0 ≤ V (z i)) (P : Poly K) : 0 ≤ V (aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    by_cases hc : c = 0
    · simp [hc]
    exact (hv _ hc).ge
  | add p q ih jh =>
    rw [map_add]
    exact (le_min ih jh).trans (V.map_add _ _)
  | mul_X p i ih =>
    rw [map_mul,aeval_X,V.map_mul]
    exact add_nonneg ih (hz i)

theorem chart_transform {z w : Fin 2 → F} (g : Fin 2 → Poly K) (e : Poly K)
    (hz : ∀ i, aeval w (g i) = z i) {β b : ℕ}
    (hb : V (aeval w e) = ↑(b:ℤ)) (m : ℕ) (P Q : Poly K)
    (heq : aeval g P = e^(m*b)*Q)
    (hq : ↑((m*β : ℕ) : ℤ) ≤ V (aeval w Q)) :
    ↑((m*(b^2+β) : ℕ) : ℤ) ≤ V (aeval z P) := by
  have h : aeval z P = aeval w (aeval g P) := by
    rw [aeval_eq_bind₁ g,aeval_bind₁,show (fun i => aeval w (g i)) = z from funext hz]
  rw [h,heq,map_mul,map_pow,V.map_mul,V.map_pow,hb,← WithTop.coe_nsmul,nsmul_eq_mul]
  rw [show ((m*(b^2+β) : ℕ) : ℤ) = ↑(m*b : ℕ) * (b:ℤ) + ↑(m*β : ℕ) by
    push_cast; ring,WithTop.coe_add]
  exact add_le_add le_rfl hq

end DML.Eigen
