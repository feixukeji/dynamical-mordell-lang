module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen

private theorem asymptotic_square {A B : ℕ}
    (h : ∀ n : ℕ, n^2 * A ≤ n*(n+1)*B) : A ≤ B := by
  by_contra! hab
  have hh := Nat.mul_le_mul_left ((B+1)^2) (show B+1 ≤ A by omega)
  have ht := h (B+1)
  nlinarith

theorem square_bound {N e β : ℕ}
    (h : ∀ n : ℕ, (n*N)^2 ≤ β*(n*(n+1)*e^2)) : N^2 ≤ β*e^2 := by
  apply asymptotic_square
  intro n
  calc
    n^2 * N^2 = (n*N)^2 := by ring
    _ ≤ β*(n*(n+1)*e^2) := h n
    _ = n*(n+1)*(β*e^2) := by ring

theorem over_degree {s : ℝ} (hs : 0 < s) {β : ℕ} (hsq : s^2 = β)
    {e f : ℕ} (he : 0 < e) (hf : 0 < f) {i j : ℤ}
    (hi : s*e < (i:ℝ)) (hj : s*f < (j:ℝ)) :
    ∃ N : ℕ, (N:ℤ) ≤ f*i ∧ (N:ℤ) ≤ e*j ∧ β*(e*f)^2 < N^2 := by
  have hi0 : 0 ≤ i := by
    have : (0:ℝ) ≤ s*e := by positivity
    exact_mod_cast (this.trans hi.le)
  have hj0 : 0 ≤ j := by
    have : (0:ℝ) ≤ s*f := by positivity
    exact_mod_cast (this.trans hj.le)
  have hfi : (0:ℤ) ≤ f*i := mul_nonneg (by positivity) hi0
  have hej : (0:ℤ) ≤ e*j := mul_nonneg (by positivity) hj0
  let N := min ((f*i : ℤ).toNat) ((e*j : ℤ).toNat)
  have hN : s*e*f < (N:ℝ) := by
    have h1 : (((f*i : ℤ).toNat) : ℝ) = (f:ℝ)*(i:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfi
    have h2 : (((e*j : ℤ).toNat) : ℝ) = (e:ℝ)*(j:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hej
    dsimp [N]
    rw [Nat.cast_min, h1,h2]
    apply lt_min
    · have := mul_lt_mul_of_pos_right hi (show (0:ℝ)<f by exact_mod_cast hf)
      nlinarith
    · have := mul_lt_mul_of_pos_left hj (show (0:ℝ)<e by exact_mod_cast he)
      nlinarith
  refine ⟨N,?_,?_,?_⟩
  · exact (Int.ofNat_le.mpr (min_le_left ..)).trans_eq (Int.toNat_of_nonneg hfi)
  · exact (Int.ofNat_le.mpr (min_le_right ..)).trans_eq (Int.toNat_of_nonneg hej)
  · have hh : (β:ℝ)*((e:ℝ)*f)^2 < (N:ℝ)^2 := by
      have hp : (0:ℝ) ≤ s*e*f := by positivity
      calc
        _ = (s*e*f)^2 := by rw [← hsq]; ring
        _ < _ := (sq_lt_sq₀ hp (by positivity)).mpr hN
    exact_mod_cast hh

end DML.Eigen
