module

public import DepthBlock

/-! A finite exceptional set causes only a bounded loss on a nonrepeating
orbit. Repetitions are treated by a separate bound at periodic points. -/
@[expose] public noncomputable section
namespace DML.Ramification
open Function Set Filter Topology

variable {A : Type} (g : A → A) (T : Set A)

def ahead (z : A) := {y ∈ T | ∃ j : ℕ, g^[j] z = y}

theorem ahead_sub (z : A) (r : ℕ) : ahead g T (g^[r] z) ⊆ ahead g T z := by
  rintro y ⟨h,j,hj⟩
  exact ⟨h,j+r,by rw [iterate_add_apply,hj]⟩

theorem ahead_drop {z : A} (hz : z ∈ T) (hn : ¬ ∃ j : ℕ, 0 < j ∧ g^[j] z = z) :
    ahead g T (g z) ⊂ ahead g T z := by
  refine ⟨ahead_sub g T z 1,fun h => ?_⟩
  obtain ⟨_,j,hj⟩ := h (show z ∈ ahead g T z from ⟨hz,0,rfl⟩)
  exact hn ⟨j+1,Nat.succ_pos _,hj⟩

theorem uniform_exponential (hf : T.Finite) (S : Set A) (hS : MapsTo g S S)
    (v : A → ℕ → ℝ)
    {D M b : ℝ} (hd : 1 ≤ D) (hm : 1 ≤ M) (hb : 1 ≤ b)
    {r : ℕ} (hr : 0 < r)
    (init : ∀ z ∈ S, ∀ k < r, v z k ≤ M)
    (step : ∀ z ∈ S, ∀ k, v z (k+1) ≤ D * v (g z) k)
    (block : ∀ z ∈ S, z ∉ T →
      (∀ k, v z (k+r) ≤ b^r * v (g^[r] z) k) ∨ (∀ k, v z k ≤ M * b^k))
    (periodic : ∀ z ∈ S, z ∈ T → (∃ j : ℕ, 0 < j ∧ g^[j] z = z) →
      ∀ k, v z k ≤ M * b^k) :
    ∀ z ∈ S, ∀ k, v z k ≤ D^T.ncard * M * b^k := by
  have hd' := zero_le_one.trans hd
  have hm' := zero_le_one.trans hm
  have hb' := zero_le_one.trans hb
  have fin (z) : (ahead g T z).Finite := hf.subset (fun _ h => h.1)
  suffices H : ∀ k z, z ∈ S → v z k ≤ D^(ahead g T z).ncard * M * b^k by
    intro z hz k
    have le : (ahead g T z).ncard ≤ T.ncard :=
      ncard_le_ncard (fun _ h => h.1) hf
    exact (H k z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd le) hm') (pow_nonneg hb' _))
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hz
    have le : M * b^k ≤ D^(ahead g T z).ncard * M * b^k :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hm' (one_le_pow₀ hd)) (pow_nonneg hb' _)
    by_cases hk : k < r
    · exact (init z hz k hk).trans ((le_mul_of_one_le_right hm' (one_le_pow₀ hb)).trans le)
    by_cases ht : z ∈ T
    · by_cases hp : ∃ j : ℕ, 0 < j ∧ g^[j] z = z
      · exact (periodic z hz ht hp k).trans le
      have hn := ncard_lt_ncard (ahead_drop g T ht hp) (fin z)
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      refine (step z hz l).trans ((mul_le_mul_of_nonneg_left
        (ih l (Nat.lt_succ_self _) _ (hS hz)) hd').trans ?_)
      calc
        _ = D^((ahead g T (g z)).ncard+1) * M * b^l := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hn) hm')
          (pow_le_pow_right₀ hb (Nat.le_succ l)) (pow_nonneg hb' _) (by positivity)
    rcases block z hz ht with hstep|stop
    case inr => exact (stop k).trans le
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hk)
    have hn := ncard_le_ncard (ahead_sub g T z r) (fin z)
    refine (hstep l).trans ((mul_le_mul_of_nonneg_left
      (ih l (by omega) _ (hS.iterate r hz)) (pow_nonneg hb' _)).trans ?_)
    calc
      _ = D^(ahead g T (g^[r] z)).ncard * M * b^(l+r) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hd hn) hm') (pow_nonneg hb' _)

end DML.Ramification
