module

public import BlowupWeights
public import MonomialValues
public import Mathlib.Algebra.Order.AddGroupWithTop

@[expose] public noncomputable section
namespace DML.Eigen

private theorem wt_first_injective {a b : ℝ} (hi : Function.Injective (wt (a,b))) :
    Function.Injective (wt (a,b-a)) := by
  classical
  intro m n he
  have hh : wt (a,b) (m + Finsupp.single 0 (n 1)) =
      wt (a,b) (n + Finsupp.single 0 (m 1)) := by
    simp [wt, Nat.cast_add] at *
    linarith
  have hh' := hi hh
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hh'
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hh'
  simp at h0 h1
  ext i
  fin_cases i <;> simp_all

private theorem wt_second_injective {a b : ℝ} (hi : Function.Injective (wt (a,b))) :
    Function.Injective (wt (a-b,b)) := by
  classical
  intro m n he
  have hh : wt (a,b) (m + Finsupp.single 1 (n 0)) =
      wt (a,b) (n + Finsupp.single 1 (m 0)) := by
    simp [wt, Nat.cast_add] at *
    linarith
  have hh' := hi hh
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hh'
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hh'
  simp at h0 h1
  ext i
  fin_cases i <;> simp_all

private theorem real_div_value {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℝ)) {x y : F} {a b : ℝ}
    (hx : v x = ↑a) (hy : v y = ↑b) : v (y/x) = ↑(b-a) := by
  rw [v.map_div, hy, hx]
  exact (WithTop.LinearOrderedAddCommGroup.coe_sub b a).symm

theorem BlowStep.real_weights {F : Type*} [Field F]
    (V : AddValuation F (WithTop ℤ)) (v : AddValuation F (WithTop ℝ))
    {x y u w : F} {a b : ℝ} (h : BlowStep V (x,y) (u,w))
    (hx : v x = ↑a) (hy : v y = ↑b) (hi : Function.Injective (wt (a,b))) :
    ∃ a' b' : ℝ, v u = ↑a' ∧ v w = ↑b' ∧ Function.Injective (wt (a',b')) := by
  cases h with
  | first _ _ _ _ =>
    exact ⟨a,b-a,hx,real_div_value v hx hy,wt_first_injective hi⟩
  | second _ _ _ _ =>
    exact ⟨a-b,b,real_div_value v hy hx,hy,wt_second_injective hi⟩

theorem BlowPath.real_weights {F : Type*} [Field F]
    (V : AddValuation F (WithTop ℤ)) (v : AddValuation F (WithTop ℝ))
    {x y u w : F} {a b : ℝ} (h : BlowPath V (x,y) (u,w))
    (hx : v x = ↑a) (hy : v y = ↑b) (hi : Function.Injective (wt (a,b))) :
    ∃ a' b' : ℝ, v u = ↑a' ∧ v w = ↑b' ∧ Function.Injective (wt (a',b')) := by
  have aux {c : F × F} (h : BlowPath V (x,y) c) :
      ∃ a' b' : ℝ, v c.1 = ↑a' ∧ v c.2 = ↑b' ∧ Function.Injective (wt (a',b')) := by
    induction h with
    | refl => exact ⟨a,b,hx,hy,hi⟩
    | @tail c d hcd hde ih =>
      obtain ⟨a',b',ha',hb',hi'⟩ := ih
      rcases c with ⟨c₁,c₂⟩
      rcases d with ⟨d₁,d₂⟩
      exact hde.real_weights V v ha' hb' hi'
  exact aux h

end DML.Eigen
