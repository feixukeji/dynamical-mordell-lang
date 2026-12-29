module

public import ExceptionalPairing
import Mathlib.Tactic.FieldSimp

/-! Orthogonal projection away from the dual exceptional divisor
and the null direction of the moving part. -/
@[expose] public noncomputable section
namespace DML.Eigen
open Matrix
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace ExceptionalForm
variable (B : ExceptionalForm ι) {Z : ι → ℝ} {t : ι}
    (dual : B.G *ᵥ Z = Pi.single t 1)

include dual

theorem read_value (V : ι → ℝ) : B.pair V Z = V t := by
  rw [pair,dual,dotProduct_single,mul_one]

theorem beta_positive : 0 < Z t := by
  have hn : Z ≠ 0 := by
    intro e
    have h := congrFun dual t
    simp [e] at h
  rw [← B.read_value dual Z]
  exact B.pos _ hn

theorem residual_nonneg (V : ι → ℝ) (hv : ∀ i, 0 ≤ (B.G *ᵥ V) i) :
    ∀ i, 0 ≤ (V - (V t / Z t) • Z) i := by
  have ht := B.beta_positive dual
  apply matrix_nonneg_of_boundary B.G B.pos B.off t
  · rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ ht.ne',sub_self]
  intro i hi
  rw [mulVec_sub,mulVec_smul,dual,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_of_ne hi,
    smul_zero,sub_zero]
  exact hv i

theorem bezout_lower (V W : ι → ℝ)
    (hv : ∀ i, 0 ≤ (B.G *ᵥ V) i) (hw : ∀ i, 0 ≤ (B.G *ᵥ W) i) :
    V t * W t ≤ Z t * B.pair V W := by
  have ht := B.beta_positive dual
  have h : 0 ≤ B.pair (V - (V t / Z t) • Z) W :=
    Finset.sum_nonneg fun i _ => mul_nonneg (B.residual_nonneg dual V hv i) (hw i)
  have e : B.pair (V - (V t / Z t) • Z) W = B.pair V W - V t / Z t * W t := by
    rw [← B.read_value dual W,B.swap W Z]
    unfold pair
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [e] at h
  field_simp at h
  linarith

theorem moving_ray {s k : ℝ} (hs : 0 < s) (hb : s^2 = Z t)
    (V : ι → ℝ) (horth : V t = s*k) (hsq : B.pair V V ≤ k^2) :
    V = (k/s) • Z ∧ B.pair V V = k^2 := by
  have e : B.pair (V - (k/s) • Z) (V - (k/s) • Z) = B.pair V V - k^2 := by
    rw [B.quad,B.read_value dual,B.read_value dual,horth,← hb]
    field_simp
    ring
  have he := B.nonneg (V - (k/s) • Z)
  have eq : B.pair V V = k^2 := by linarith
  refine ⟨sub_eq_zero.mp (Classical.byContradiction fun hn => ?_),eq⟩
  have hp : 0 < B.pair (V - (k/s) • Z) (V - (k/s) • Z) := B.pos _ hn
  linarith

end ExceptionalForm

end DML.Eigen
