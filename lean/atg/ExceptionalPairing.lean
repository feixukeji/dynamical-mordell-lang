module

public import ExceptionalMatrix
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp

/-! Intersection calculations in the strict-transform basis.
The sign convention is Gᵢⱼ = −Eᵢ·Eⱼ. -/
@[expose] public noncomputable section
namespace DML.Eigen
open Matrix
open scoped Matrix

variable {ι : Type} [Fintype ι]

structure ExceptionalForm (ι : Type) [Fintype ι] where
  G : Matrix ι ι ℝ
  symm : Gᵀ = G
  pos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x)
  off : ∀ i j, i ≠ j → G i j ≤ 0

namespace ExceptionalForm
variable (B : ExceptionalForm ι)

def pair (x y : ι → ℝ) := x ⬝ᵥ (B.G *ᵥ y)

theorem swap (x y : ι → ℝ) : B.pair x y = B.pair y x := by
  unfold pair
  rw [dotProduct_mulVec,← mulVec_transpose,B.symm,dotProduct_comm]

theorem nonneg (x : ι → ℝ) : 0 ≤ B.pair x x := by
  by_cases h : x = 0
  · simp [h,pair]
  exact (B.pos x h).le

theorem quad (x y : ι → ℝ) (a : ℝ) :
    B.pair (x - a • y) (x - a • y) =
      B.pair x x - 2 * a * B.pair x y + a^2 * B.pair y y := by
  have hs := B.swap y x
  unfold pair at *
  rw [mulVec_sub,mulVec_smul,sub_dotProduct,smul_dotProduct,dotProduct_sub,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hs]
  ring

theorem cauchy (x y : ι → ℝ) : B.pair x y ^ 2 ≤ B.pair x x * B.pair y y := by
  by_cases hy : y = 0
  · simp [hy,pair]
  have hp : 0 < B.pair y y := B.pos _ hy
  have h := B.nonneg (x - (B.pair x y / B.pair y y) • y)
  rw [B.quad] at h
  field_simp at h
  linarith

theorem skew (x y : ι → ℝ) {c d α β : ℝ} (hb : 0 < β)
    (hx : B.pair x x = α) (hy : B.pair y y = d^2 * β)
    (hxy : B.pair x y = c * β) : c^2 * β ≤ d^2 * α := by
  apply (mul_le_mul_iff_left₀ hb).mp
  have h := B.cauchy x y
  rw [hx,hy,hxy] at h
  linarith

theorem no_increasing_image (x y : ι → ℝ) {d α β : ℝ} (hd : 0 < d) (hb : 0 < β)
    (hx : B.pair x x = α) (hy : B.pair y y = d^2 * β) (hxy : B.pair x y = d * β) :
    ¬ α < β := not_lt_of_ge ((mul_le_mul_iff_right₀ (pow_pos hd 2)).mp (B.skew x y hb hx hy hxy))

end ExceptionalForm

end DML.Eigen
