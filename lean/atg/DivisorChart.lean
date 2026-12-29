module

public import IntegralDerivative
public import WeightChart
public import Mathlib.Algebra.Order.AddGroupWithTop

/-! The final affine chart has coordinates r = x/y and t = y.
The exceptional line is t = 0. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

structure DivisorChart (K : Type) [Field K] [Algebra K F] (V : AddValuation F (WithTop ℤ))
    (x y : F) : Prop where
  gen : IntermediateField.adjoin K ({x,y} : Set F) = ⊤
  hy : V y = 1
  direction : ∀ P : Polynomial K, P ≠ 0 → V (Polynomial.aeval (x/y) P) = 0

namespace DivisorChart

variable {x y : F} (E : DivisorChart K V x y)

include E

theorem parameter_value : V (x/y) = 0 := by
  simpa using E.direction Polynomial.X Polynomial.X_ne_zero

theorem parameter_ne : y ≠ 0 :=
  V.ne_top_iff.mp (by rw [E.hy]; exact WithTop.coe_ne_top)

theorem trivial (c : K) (hc : c ≠ 0) : V (algebraMap K F c) = 0 := by
  simpa using E.direction (Polynomial.C c) (by simpa using hc)

theorem generates : IntermediateField.adjoin K ({x/y,y} : Set F) = ⊤ := by
  let L := IntermediateField.adjoin K ({x/y,y} : Set F)
  have hr : x/y ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  have hy : y ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  have hx : x ∈ L := by simpa [div_mul_cancel₀ _ E.parameter_ne] using L.mul_mem hr hy
  apply top_unique
  rw [← E.gen]
  exact IntermediateField.adjoin_le_iff.mpr (by
    intro z hz
    rcases hz with rfl|hz
    · exact hx
    · exact (show z = y from hz).symm ▸ hy)

theorem derivative_bound (D : Derivation K F F)
    (hr : 0 ≤ V (D (x/y))) (ht : 0 ≤ V (D y)) (n : ℕ) (a : F)
    (hv : V a = ↑((n+1 : ℕ) : ℤ)) : ↑(n:ℤ) ≤ V (D a) := by
  induction n generalizing a with
  | zero =>
    apply derivative_integral x y E.gen E.hy E.direction D hr ht
    rw [hv]
    decide
  | succ n ih =>
    have he : V (a/y) = ↑((n+1:ℕ) : ℤ) := by
      rw [V.map_div,hv,E.hy,← WithTop.coe_one,← WithTop.LinearOrderedAddCommGroup.coe_sub]
      simp
    have hl := ih _ he
    have eq : D a = y * D (a/y) + (a/y) * D y := by
      rw [← smul_eq_mul,← smul_eq_mul,← D.leibniz,mul_div_cancel₀ _ E.parameter_ne]
    rw [eq]
    apply le_trans _ (V.map_add ..)
    rw [V.map_mul,V.map_mul,E.hy,he]
    refine le_min ?_ (le_add_of_nonneg_right ht)
    rw [Nat.cast_succ,WithTop.coe_add,WithTop.coe_one,add_comm]
    exact add_le_add le_rfl hl

end DivisorChart

end DML.Eigen
