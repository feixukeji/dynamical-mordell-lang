module

public import PointTower
public import JacobianFormula
public import ClusterSeries

/-! The numerical canonical bound from the actual coordinate changes.
Only a lower bound on the ramification order is needed. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable {V : AddValuation F (WithTop ℤ)}
variable {x y a b : F} {β A : ℕ}
    (E : DivisorChart K V x y) (S : PointTower K V (x/y) y a b β A)
    {φ : F →ₐ[K] F} {d : ℕ} (hd : 1 < d)
    (he : ∀ q, V (φ q) = d • V q)
    (g : PlaneExpression ![a,b] V φ d)

include E S he hd

theorem ramification_order [CharZero K] :
    g.ramification ≠ 0 ∧
    ↑(((d-1)*(A+1):ℕ):ℤ) ≤ V (aeval ![a,b] g.ramification) := by
  obtain ⟨D,hD⟩ := E.partials
  have hj : (aeval ![a,b] g.Q)^3 * jac D (φ a) (φ b) =
      aeval ![a,b] g.ramification * jac D a b := g.formula D
  constructor
  · intro hz
    rw [hz,map_zero,zero_mul] at hj
    exact mul_ne_zero (pow_ne_zero _ g.denom_ne) (S.pulled_ne E hD φ) hj
  have h := congrArg V hj
  rw [V.map_mul,V.map_pow,g.unitValue,smul_zero,zero_add,V.map_mul,S.discrepancy hD] at h
  apply (WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := (A:ℤ)))).mp
  rw [← h,← WithTop.coe_add]
  have eq : (((d-1)*(A+1):ℕ):ℤ) + A = (d:ℤ)*A + (d-1) := by
    rw [Nat.cast_mul,Nat.cast_sub hd.le,Nat.cast_add,Nat.cast_one]
    ring
  rw [eq]
  exact S.pulled_lower E hD (by omega) he

include g in
theorem canonical_estimate [CharZero K] {s : ℝ} (hs : 0 < s)
    (bound : SlopeBound K ![a,b] V s) : (A:ℝ)+1 ≤ 3*s := by
  obtain ⟨hn,horder⟩ := ramification_order E S hd he g
  have h := (bound _ hn _ horder).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (g.degree_ramification (by omega))) hs.le)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < ↑(d-1:ℕ) from Nat.cast_pos.mpr (by omega))).mp
  push_cast at h
  linarith

include g in
theorem tower_series [CharZero K] {s : ℝ} (hs : 0 < s) (hsq : s^2 = β)
    (bound : SlopeBound K ![a,b] V s) :
    ∃ n : ℕ, 0 < n ∧ s = n ∧ ∀ m : ℕ, HasSeries K ![a,b] V (2*m*n) (2*m*β) (m+1) :=
  (S.cluster E).series E.trivial hs hsq bound (canonical_estimate E S hd he g hs bound)

end DML.Eigen
