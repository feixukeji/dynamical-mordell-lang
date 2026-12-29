module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! A finite divided-difference argument for the interpolation step in §4.
No extension from integer samples to an analytic function is necessary. -/
@[expose] public noncomputable section
namespace DML.Newton
open Filter Function IsUltrametricDist
variable {K : Type*} [NormedField K] [CharZero K] {x : ℕ → ℕ}

def dd (x : ℕ → ℕ) (f : ℕ → K) : ℕ → ℕ → K
  | 0, i => f (x i)
  | m+1, i => (dd x f m (i+1) - dd x f m i) / ((x (i+m+1) : K) - x i)

omit [CharZero K] in
theorem dd_zero (f : ℕ → K) (m i : ℕ) (h : ∀ j, i ≤ j → j ≤ i+m → f (x j) = 0) :
    dd x f m i = 0 := by
  induction m generalizing i with
  | zero => exact h i le_rfl le_rfl
  | succ m ih =>
    rw [dd,ih (i+1) (fun j l r => h j (by omega) (by omega)),
      ih i (fun j l r => h j l (by omega)),sub_zero,zero_div]

omit [CharZero K] in
theorem dd_sum (c : ℕ → K) (F : ℕ → ℕ → K) (N m i : ℕ) :
    dd x (fun n => ∑ j ∈ Finset.range N, c j * F j n) m i =
      ∑ j ∈ Finset.range N, c j * dd x (F j) m i := by
  induction m generalizing i with
  | zero => simp only [dd]
  | succ m ih =>
    rw [dd, ih, ih, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [dd, ← mul_sub, div_eq_mul_inv, mul_assoc]

theorem denom (K : Type*) [NormedField K] [CharZero K] (hx : StrictMono x) (i m : ℕ) :
    (x (i+m+1) : K) - x i ≠ 0 :=
  sub_ne_zero.mpr (Nat.cast_injective.ne (hx (by omega : i < i+m+1)).ne')

theorem dd_mul (hx : StrictMono x) (f : ℕ → K) (a : K) (m i : ℕ) :
    dd x (fun n => ((n : K) - a) * f n) (m+1) i =
      ((x i : K) - a) * dd x f (m+1) i + dd x f m (i+1) := by
  induction m generalizing i with
  | zero =>
    simp only [dd, Nat.add_zero]
    have h : (x (i+1) : K) - x i ≠ 0 := denom K hx i 0
    field_simp
    ring
  | succ m ih =>
    have h := denom K hx i (m+1)
    have he : dd x f m (i+1+1) - dd x f m (i+1) =
        dd x f (m+1) (i+1) * ((x (i+(m+1)+1) : K) - x (i+1)) := by
      rw [dd,show i+(m+1)+1 = i+1+m+1 by omega, div_mul_cancel₀ _ (denom K hx (i+1) m)]
    rw [dd,ih,ih]
    conv_rhs => lhs; rhs; rw [dd]
    rw [div_eq_iff h]
    rw [show dd x f m (i+1+1) = _ from (sub_eq_iff_eq_add.mp he)]
    field_simp
    ring

def falling (K : Type*) [NormedField K] (j n : ℕ) : K := n.descFactorial j

omit [CharZero K] in
theorem falling_succ (K : Type*) [NormedField K] (j : ℕ) :
    falling K (j+1) = fun n : ℕ => ((n : K) - j) * falling K j n := by
  funext n
  unfold falling
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  by_cases h : j ≤ n
  · rw [Nat.cast_sub h]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h)]

variable [IsUltrametricDist K]

theorem dd_falling (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K]
    (hx : StrictMono x) (j m i : ℕ) :
    (j < m → dd x (falling K j) m i = 0) ∧
    (j = m → dd x (falling K j) m i = 1) ∧
    ‖dd x (falling K j) m i‖ ≤ 1 := by
  induction j generalizing m i with
  | zero =>
    cases m with
    | zero => simp [dd,falling]
    | succ m =>
      have h (r l : ℕ) : dd x (falling K 0) (r+1) l = 0 := by
        induction r generalizing l with
        | zero => simp [dd,falling]
        | succ r ih => rw [dd,ih,ih,sub_zero,zero_div]
      simp [h]
  | succ j ih =>
    cases m with
    | zero => exact ⟨by omega,by omega,norm_natCast_le_one K _⟩
    | succ m =>
      rw [falling_succ,dd_mul hx]
      obtain ⟨ha,_,hna⟩ := ih (m+1) i
      obtain ⟨hb,hc,hnb⟩ := ih m (i+1)
      refine ⟨fun h => ?_,fun h => ?_,?_⟩
      · rw [ha (by omega),hb (by omega),mul_zero,zero_add]
      · rw [ha (by omega),hc (by omega),mul_zero,zero_add]
      · apply (norm_add_le_max _ _).trans
        refine max_le ?_ hnb
        rw [norm_mul,sub_eq_add_neg]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hna
        exact (norm_add_le_max _ _).trans (max_le (norm_natCast_le_one K _)
          (by rw [norm_neg]; exact norm_natCast_le_one K _))

end DML.Newton
