module

public import DivisorChart
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-! At the generic point of the exceptional line, an eigenvalue d
on the valuation costs at least d−1 in the Jacobian. This lower bound
is all that is needed in the canonical intersection estimate. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

def jac (D : Fin 2 → Derivation K F F) (a b : F) : F :=
  D 0 a * D 1 b - D 1 a * D 0 b

structure Partials (D : Fin 2 → Derivation K F F) (u t : F) : Prop where
  du : D 0 u = 1
  dt : D 0 t = 0
  eu : D 1 u = 0
  et : D 1 t = 1

variable {x y : F} {D : Fin 2 → Derivation K F F}
    (E : DivisorChart K V x y) (hD : Partials D (x/y) y)
    {φ : F →ₐ[K] F} {d : ℕ} (hd : 0 < d) (he : ∀ a, V (φ a) = d • V a)

include hD in
theorem Partials.det_one : jac D (x/y) y = 1 := by
  simp [jac,hD.du,hD.dt,hD.eu,hD.et]

include E hD he hd in
theorem terminal_lower :
    ↑((d:ℤ)-1) ≤ V (jac D (φ (x/y)) (φ y)) := by
  have h (i : Fin 2) : 0 ≤ V (D i (x/y)) ∧ 0 ≤ V (D i y) := by
    fin_cases i <;> simp [hD.du,hD.dt,hD.eu,hD.et]
  have hr (i) : 0 ≤ V (D i (φ (x/y))) := by
    apply derivative_integral x y E.gen E.hy E.direction _ (h i).1 (h i).2
    rw [he,E.parameter_value,smul_zero]
  have ht (i) : ↑((d:ℤ)-1) ≤ V (D i (φ y)) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Nat.cast_succ,add_sub_cancel_right]
    apply E.derivative_bound _ (h i).1 (h i).2
    rw [he,E.hy,← WithTop.coe_one,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one]
  apply le_trans _ (V.map_sub _ _)
  rw [V.map_mul,V.map_mul]
  exact le_min ((ht 1).trans (le_add_of_nonneg_left (hr 0)))
    ((ht 0).trans (le_add_of_nonneg_left (hr 1)))

theorem jac_left (D : Fin 2 → Derivation K F F) (x y : F) (c : K) :
    jac D x (x * (y + algebraMap K F c)) = x * jac D x y := by
  simp only [jac,Derivation.leibniz,map_add,Derivation.map_algebraMap,smul_eq_mul]
  ring

theorem jac_right (D : Fin 2 → Derivation K F F) (x y : F) (c : K) :
    jac D ((x + algebraMap K F c) * y) y = y * jac D x y := by
  simp only [jac,Derivation.leibniz,map_add,Derivation.map_algebraMap,smul_eq_mul]
  ring

end DML.Eigen
