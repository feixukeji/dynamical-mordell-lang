module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public noncomputable section
namespace DML.Eigen
open Relation

variable {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ))

/-- The two coordinate charts of a blowup at the origin, selected by the
strict order of the two positive valuation weights. -/
inductive BlowStep : F × F → F × F → Prop
  | first (x y : F) (h0 : 0 < v x) (h : v x < v y) :
      BlowStep (x,y) (x,y/x)
  | second (x y : F) (h0 : 0 < v y) (h : v y < v x) :
      BlowStep (x,y) (x/y,y)

/-- A finite sequence of such coordinate changes. -/
abbrev BlowPath := ReflTransGen (BlowStep v)

set_option backward.isDefEq.respectTransparency false in
private theorem val_div_sub {x y : F} {m n : ℕ}
    (hx : v x = (m : ℤ)) (hy : v y = (n : ℤ)) (hmn : m ≤ n) :
    v (y / x) = ((n-m : ℕ) : ℤ) := by
  rw [v.map_div, hx, hy, Nat.cast_sub hmn]
  norm_cast

set_option backward.isDefEq.respectTransparency false in
theorem exists_equal_unit_weights {x y : F} {m n : ℕ}
    (hx : v x = (m : ℤ)) (hy : v y = (n : ℤ))
    (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    ∃ u w : F, BlowPath v (x,y) (u,w) ∧ v u = 1 ∧ v w = 1 := by
  have aux : ∀ k : ℕ, ∀ (m n : ℕ) (x y : F), m+n = k →
      v x = (m : ℤ) → v y = (n : ℤ) → 0 < m → 0 < n → m.Coprime n →
      ∃ u w : F, BlowPath v (x,y) (u,w) ∧ v u = 1 ∧ v w = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m n x y hsum hx hy hm hn hc
      rcases lt_trichotomy m n with hmn | hmn | hnm
      · have hv0 : 0 < v x := by rw [hx]; exact_mod_cast hm
        have hvlt : v x < v y := by rw [hx,hy]; exact_mod_cast hmn
        obtain ⟨u,w,hw,hu,hw'⟩ := ih (m+(n-m)) (by omega) m (n-m) x (y/x)
          rfl hx (val_div_sub v hx hy hmn.le) hm (by omega)
          ((Nat.coprime_sub_self_right hmn.le).mpr hc)
        exact ⟨u,w,(ReflTransGen.single (BlowStep.first x y hv0 hvlt)).trans hw,hu,hw'⟩
      · subst n
        have hm' : m = 1 := by simpa using hc
        subst m
        exact ⟨x,y,ReflTransGen.refl,by simpa using hx,by simpa using hy⟩
      · have hv0 : 0 < v y := by rw [hy]; exact_mod_cast hn
        have hvlt : v y < v x := by rw [hx,hy]; exact_mod_cast hnm
        obtain ⟨u,w,hw,hu,hw'⟩ := ih ((m-n)+n) (by omega) (m-n) n (x/y) y
          rfl (val_div_sub v hy hx hnm.le) hy (by omega) hn
          ((Nat.coprime_sub_self_left hnm.le).mpr hc)
        exact ⟨u,w,(ReflTransGen.single (BlowStep.second x y hv0 hvlt)).trans hw,hu,hw'⟩
  exact aux _ m n x y rfl hx hy hm hn hc

private theorem adjoin_pair_div {K : Type*} [Field K] [Algebra K F]
    (x y : F) (hx : x ≠ 0) :
    IntermediateField.adjoin K ({x, y/x} : Set F) =
      IntermediateField.adjoin K ({x,y} : Set F) := by
  let A := IntermediateField.adjoin K ({x,y} : Set F)
  let B := IntermediateField.adjoin K ({x,y/x} : Set F)
  have ax : x ∈ A := IntermediateField.subset_adjoin K _ (by simp)
  have ay : y ∈ A := IntermediateField.subset_adjoin K _ (by simp)
  have bx : x ∈ B := IntermediateField.subset_adjoin K _ (by simp)
  have by' : y/x ∈ B := IntermediateField.subset_adjoin K _ (by simp)
  change B = A
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rcases (Set.mem_insert_iff.mp hz) with rfl | hz
    · exact ax
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact A.div_mem ay ax
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    rcases (Set.mem_insert_iff.mp hz) with rfl | hz
    · exact bx
    · rw [Set.mem_singleton_iff] at hz
      subst z
      have hh := B.mul_mem bx by'
      rwa [mul_div_cancel₀ y hx] at hh

theorem BlowStep.adjoin_eq {K : Type*} [Field K] [Algebra K F]
    {a b : F × F} (h : BlowStep v a b) :
    IntermediateField.adjoin K ({b.1,b.2} : Set F) =
      IntermediateField.adjoin K ({a.1,a.2} : Set F) := by
  cases h with
  | first x y h0 h =>
    exact adjoin_pair_div x y (v.ne_top_iff.mp (ne_top_of_lt h))
  | second x y h0 h =>
    have hh := adjoin_pair_div (K := K) y x (v.ne_top_iff.mp (ne_top_of_lt h))
    simpa only [Set.pair_comm] using hh

theorem BlowPath.adjoin_eq {K : Type*} [Field K] [Algebra K F]
    {a b : F × F} (h : BlowPath v a b) :
    IntermediateField.adjoin K ({b.1,b.2} : Set F) =
      IntermediateField.adjoin K ({a.1,a.2} : Set F) := by
  induction h with
  | refl => rfl
  | @tail b c hab hbc ih => exact (hbc.adjoin_eq v).trans ih

end DML.Eigen
