module

public import ExceptionalFractions
public import Mathlib.Algebra.Order.AddGroupWithTop

/-! Extension of an integral order to an explicitly presented
fraction field, retaining its normalization. -/
@[expose] public noncomputable section
namespace DML.Eigen

theorem extend_order {R F : Type} [CommRing R] [Field F]
    (j : R →+* F) (hi : Function.Injective j)
    (hs : ∀ r : F, ∃ a b : R, r = j a / j b)
    (v : AddValuation R (WithTop ℤ)) (hf : ∀ a, a ≠ 0 → v a ≠ ⊤) :
    ∃ W : AddValuation F (WithTop ℤ), ∀ a, W (j a) = v a := by
  classical
  have hex (r : F) : ∃ a b : R, j b ≠ 0 ∧ r * j b = j a := by
    by_cases h : r = 0
    · exact ⟨0,1,by simp,by simp [h]⟩
    obtain ⟨a,b,he⟩ := hs r
    have hb : j b ≠ 0 := fun hb => h (by rw [he,hb,div_zero])
    exact ⟨a,b,hb,(eq_div_iff hb).mp he⟩
  choose A B hn he using hex
  have hval {b} (hb : j b ≠ 0) : v b ≠ ⊤ := hf b (fun e => hb (by rw [e,map_zero]))
  choose k hk using fun r => WithTop.ne_top_iff_exists.mp (hval (hn r))
  let w (r : F) := v (A r) + ↑(-k r)
  have heq (r : F) {a b : R} (hb : j b ≠ 0) (h : r * j b = j a) :
      w r + v b = v a := by
    have hcross : A r * b = a * B r := hi (by
      rw [map_mul,map_mul,← he,← h,mul_right_comm])
    have hw : w r + v (B r) = v (A r) := by
      rw [← hk]
      unfold w
      rw [add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,add_zero]
    apply WithTop.add_right_cancel (hval (hn r))
    rw [add_right_comm,hw,← v.map_mul,hcross,v.map_mul]
  have hj (a : R) : w (j a) = v a := by
    simpa using heq (j a) (a := a) (b := 1) (by simp) (by simp)
  have hw0 : w 0 = ⊤ := by simpa using hj 0
  have hw1 : w 1 = 0 := by simpa using hj 1
  have hmul (r s : F) : w (r*s) = w r + w s := by
    have hne : j (B r * B s) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hn r) (hn s)
    apply WithTop.add_right_cancel (hval hne)
    rw [heq _ hne (a := A r * A s) (by rw [map_mul,map_mul,← he,← he,mul_mul_mul_comm]),
      v.map_mul,v.map_mul,add_add_add_comm (w r) (w s),heq _ (hn r) (he r),heq _ (hn s) (he s)]
  have hadd (r s : F) : min (w r) (w s) ≤ w (r+s) := by
    have hne : j (B r * B s) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (hn r) (hn s)
    apply (WithTop.add_le_add_iff_right (hval hne)).mp
    rw [heq _ hne (a := A r * B s + A s * B r) (by
      rw [map_add,map_mul,map_mul,map_mul,← he,← he,add_mul,mul_assoc,mul_right_comm s,
        mul_assoc s]),v.map_mul,← min_add_add_right,← add_assoc,heq _ (hn r) (he r),
      add_comm (v (B r)),← add_assoc,heq _ (hn s) (he s),← v.map_mul,← v.map_mul]
    exact v.map_add _ _
  exact ⟨AddValuation.of w hw0 hw1 hadd hmul,hj⟩

end DML.Eigen
