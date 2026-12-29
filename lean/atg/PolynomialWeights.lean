module

public import GeneralizedDirections
public import DirectionBracket
import Mathlib.Tactic.Linarith

/-! A homogeneous eigenform has weight at most its degree times
the largest linear weight. In the equality case all generalized
directions of strictly smaller weight annihilate it. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial Matrix
open scoped Matrix

variable {K : Type} [Field K]
variable {M : Mat K}

theorem dd_homogeneous {n : ℕ} (hn : 0 < n) {P : Form K} (hp : P.IsHomogeneous n)
    (x : Triple K) : (dd x P).IsHomogeneous (n-1) := by
  simpa only [zero_add] using dir_homogeneous (fun i => C (x i))
    (fun _ => isHomogeneous_C _ _) hp hn

theorem derivative_descent {P : Form K} {r ν : K}
    (he : dir (rowField M) P = C r * P)
    (h : ∀ x : Triple K, dir (rowField M) (dd x P) = C (r-ν) * dd x P → dd x P = 0) :
    Module.End.maxGenEigenspace M.toLin' ν ≤ annihilator P := by
  intro x hx
  obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  clear hx
  change dd x P = 0
  induction k generalizing x with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hk
    rw [hk]
    simp [dd,dir]
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at hk
    have hz : dd (M *ᵥ x - ν • x) P = 0 := ih hk
    have eq : dd (M *ᵥ x) P = C ν * dd x P := by
      have hr := dd_add (M *ᵥ x - ν • x) (ν • x) P
      rwa [sub_add_cancel,hz,zero_add,dd_smul] at hr
    apply h
    rw [direction_bracket,he,dd_C_mul,eq,map_sub,sub_mul]

variable [CharZero K] [IsAlgClosed K] (M : Mat K) (w : K →ₗ[ℚ] ℚ) (μ : K)
    (hw : ∀ ν, IsValue M ν → w ν ≤ w μ)
include hw

theorem vanishes_above (n : ℕ) (P : Form K) (r : K) (hp : P.IsHomogeneous n)
    (he : dir (rowField M) P = C r * P)
    (hgt : (n:ℚ) * w μ < w r) : P = 0 := by
  induction n generalizing P r with
  | zero =>
    have hn : r ≠ 0 := by intro hz; simp [hz] at hgt
    have hP : dir (rowField M) P = 0 := by rw [homogeneous_constant hp,dir_C]
    exact (mul_eq_zero.mp (he.symm.trans hP)).resolve_left (C_ne_zero.mpr hn)
  | succ n ih =>
    apply homogeneous_vanish (Nat.succ_pos n) hp
    apply annihilator_top M
    intro ν hv
    apply derivative_descent he
    intro x hx
    apply ih _ _ (dd_homogeneous (Nat.succ_pos n) hp x) hx
    rw [map_sub]
    push_cast at hgt
    linarith [hw ν hv]

theorem extreme_annihilator {n : ℕ} (hn : 0 < n) {P : Form K} (hp : P.IsHomogeneous n)
    (he : dir (rowField M) P = C ((n:K)*μ) * P) {ν : K} (hν : w ν < w μ) :
    Module.End.maxGenEigenspace M.toLin' ν ≤ annihilator P := by
  apply derivative_descent he
  intro x hx
  apply vanishes_above M w μ hw _ _ _ (dd_homogeneous hn hp x) hx
  rw [map_sub,← nsmul_eq_mul n μ,map_nsmul,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one]
  linarith

end DML.ProjectivePlane
