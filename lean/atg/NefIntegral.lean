module

public import NefApproximation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen

set_option backward.isDefEq.respectTransparency false in
theorem nef_integral {s a : ℝ} {β : ℕ} (hs : 0 < s) (hs2 : s^2 = β)
    (ha : a+1 ≤ 3*s)
    (h : ∀ m k : ℕ, (k : ℝ) < (m : ℝ)*s →
      (k : ℝ)^2-(m : ℝ)^2*β+3*k-m*a ≤ 0) :
    ∃ n : ℕ, 0 < n ∧ s = n ∧ ∀ m : ℕ, (m : ℝ) ≤
      ((m : ℝ)*n)^2-(m : ℝ)^2*β+3*((m : ℝ)*n)-m*a := by
  have hn : ¬ Irrational s := by
    intro hi
    obtain ⟨m,k,_,hk,hh⟩ := nef_approximation hs hi 0
    have he : (k : ℝ)^2-(m : ℝ)^2*β+3*k-m*a =
        (m : ℝ)*(1-2*s*((m : ℝ)*s-k))+((m : ℝ)*s-k)^2-3*((m : ℝ)*s-k) +
          (m : ℝ)*(3*s-a-1) := by
      rw [← hs2]
      ring
    have hnon : 0 ≤ (m : ℝ)*(3*s-a-1) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hb := h m k hk
    rw [he] at hb
    norm_num at hh
    linarith
  obtain ⟨z,hz⟩ := integer_of_square hs2 hn
  have hzpos : 0 < z := by exact_mod_cast (show (0 : ℝ) < (z : ℝ) by rwa [← hz])
  let n := z.toNat
  have hn' : 0 < n := by dsimp [n]; omega
  have he : s = (n : ℝ) := by
    have he' : (n : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hzpos.le
    exact hz.trans he'.symm
  refine ⟨n,hn',he,?_⟩
  intro m
  have hb : (β : ℝ) = (n : ℝ)^2 := by rw [← hs2, he]
  rw [hb]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hnon : 0 ≤ (m : ℝ)*(3*s-a-1) := mul_nonneg hm (by linarith)
  rw [he] at hnon
  nlinarith only [hnon]

end DML.Eigen
