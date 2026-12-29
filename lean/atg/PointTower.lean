module

public import IndependentJacobian
public import PlaneCluster

/-! A string of translated affine blowup charts. The first two
arguments after the valuation are the last coordinates. Each step
writes the old coordinates as polynomials in the next ones. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}

inductive PointTower (K : Type) [Field K] [Algebra K F]
    (V : AddValuation F (WithTop ℤ)) (r t : F) : F → F → ℕ → ℕ → Prop
  | stop : PointTower K V r t r t 0 0
  | left {u w : F} {β A l : ℕ} (c : K) (hp : 0 < l) (hl : V u = ↑(l:ℤ))
      (next : PointTower K V r t u w β A) :
      PointTower K V r t u (u * (w + algebraMap K F c)) (l^2+β) (l+A)
  | right {u w : F} {β A l : ℕ} (c : K) (hp : 0 < l) (hl : V w = ↑(l:ℤ))
      (next : PointTower K V r t u w β A) :
      PointTower K V r t ((u + algebraMap K F c) * w) w (l^2+β) (l+A)

namespace PointTower
variable {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A)

include E S in
theorem cluster : Cluster K V ![a,b] β A := by
  induction S with
  | stop =>
    refine .stop _ (fun i => ?_)
    fin_cases i
    · exact E.parameter_value.ge
    · change 0 ≤ V y
      rw [E.hy]; decide
  | @left u w β A l c _ hl _ ih =>
    let g : Fin 2 → Poly K := ![X 0,X 0 * (X 1 + C c)]
    apply Cluster.step (b := l) g (X 0) (X_ne_zero _ ) _ _ _ ih
    · intro i
      fin_cases i
      · exact dvd_rfl
      · exact dvd_mul_right ..
    · intro i
      fin_cases i <;> simp [g]
    · simpa using hl
  | @right u w β A l c _ hl _ ih =>
    let g : Fin 2 → Poly K := ![(X 0 + C c) * X 1,X 1]
    apply Cluster.step (b := l) g (X 1) (X_ne_zero _ ) _ _ _ ih
    · intro i
      fin_cases i
      · exact dvd_mul_left ..
      · exact dvd_rfl
    · intro i
      fin_cases i <;> simp [g]
    · simpa using hl

variable {D : Fin 2 → Derivation K F F} (hD : Partials D (x/y) y)

include S hD in
theorem discrepancy : V (jac D a b) = ↑(A:ℤ) := by
  induction S with
  | stop => rw [hD.det_one,V.map_one]; rfl
  | left c _ hl _ ih => rw [jac_left,V.map_mul,hl,ih,Nat.cast_add,WithTop.coe_add]
  | right c _ hl _ ih => rw [jac_right,V.map_mul,hl,ih,Nat.cast_add,WithTop.coe_add]

include E S hD in
theorem pulled_ne [CharZero K] (φ : F →ₐ[K] F) : jac D (φ a) (φ b) ≠ 0 := by
  induction S with
  | stop => exact jac_ne_zero φ hD _ _ E.generates
  | @left u w β A l c _ hl _ ih =>
    have hn : u ≠ 0 := V.ne_top_iff.mp (by rw [hl]; exact WithTop.coe_ne_top)
    rw [map_mul,map_add,φ.commutes,jac_left]
    exact mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr hn) ih
  | @right u w β A l c _ hl _ ih =>
    have hn : w ≠ 0 := V.ne_top_iff.mp (by rw [hl]; exact WithTop.coe_ne_top)
    rw [map_mul,map_add,φ.commutes,jac_right]
    exact mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr hn) ih

include E S hD in
theorem pulled_lower {φ : F →ₐ[K] F} {d : ℕ} (hd : 0 < d)
    (he : ∀ q, V (φ q) = d • V q) :
    ↑((d:ℤ)*A + (d-1)) ≤ V (jac D (φ a) (φ b)) := by
  induction S with
  | stop =>
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact terminal_lower E hD hd he
  | left c _ hl _ ih =>
    rw [map_mul,map_add,φ.commutes,jac_left,V.map_mul,he,hl,← WithTop.coe_nsmul,
      nsmul_eq_mul,Nat.cast_add,mul_add,add_assoc,WithTop.coe_add]
    exact add_le_add le_rfl ih
  | right c _ hl _ ih =>
    rw [map_mul,map_add,φ.commutes,jac_right,V.map_mul,he,hl,← WithTop.coe_nsmul,
      nsmul_eq_mul,Nat.cast_add,mul_add,add_assoc,WithTop.coe_add]
    exact add_le_add le_rfl ih

end PointTower

end DML.Eigen
