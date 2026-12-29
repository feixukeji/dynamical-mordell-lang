module

public import LinearTransport
public import Mathlib.Data.Set.Card

/-! Composition of homogeneous lifts preserves the same linear
direction. The multiplier is multiplicative under composition. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K]
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
open Axes
open scoped Matrix

variable {u v : space K ⟶ space K} {n m : ℕ}
    (g : PlaneForms u n) (h : PlaneForms v m) (hu : u ≫ base K = base K)

def PlaneForms.comp (hu : u ≫ base K = base K) :
    PlaneForms (u ≫ v) (n*m) where
  F i := g.subst (h.F i)
  unit := g.unit^m * Units.map u.rawMap.toMonoidHom h.unit
  homogeneous i := g.subst_degree (h.homogeneous i)
  pull_coord i := by
    rw [g.pull hu (h.homogeneous i),h.pull_coord,map_mul,Scheme.Hom.comp_rawMap]
    change _ = (g.unit.val ^ m * u.rawMap h.unit.val) * u.rawMap (v.rawMap (coord K i))
    rw [mul_assoc]

theorem Acts.comp {M : Mat K} {a b : K} (hu : u ≫ base K = base K)
    (ha : Acts M a g.F) (hb : Acts M b h.F) :
    Acts M (a*b) (g.comp h hu).F := by
  intro i
  change dir (rowField M) (g.subst (h.F i)) =
    C (a*b) * ∑ j, C (M i j) * g.subst (h.F j)
  have hsub (k) : g.subst (rowField M k) = ∑ j, C (M k j) * g.F j := by
    simp only [rowField,linForm,PlaneForms.subst,map_sum,map_mul,aeval_C,algebraMap_eq,aeval_X]
  have hdir (k) : dir (rowField M) (g.F k) = C a * g.subst (rowField M k) :=
    (ha k).trans (by rw [hsub])
  calc
    _ = C a * g.subst (dir (rowField M) (h.F i)) := by
      rw [PlaneForms.subst,dir_aeval]
      simp only [hdir]
      simp only [dir,PlaneForms.subst,map_sum,map_mul,Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [hb]
      simp only [map_mul,map_sum,PlaneForms.subst,aeval_C,algebraMap_eq,mul_assoc]

theorem Acts.iterate {M : Mat K} {a : K} (hu : u ≫ base K = base K)
    (ha : Acts M a g.F) (k : ℕ) (hk : 0 < k) :
    ∃ w : PlaneForms (morphismIterate u k) (n^k), Acts M (a^k) w.F := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      rw [show morphismIterate u (0+1) = u by simp [morphismIterate],pow_one,pow_one]
      exact ⟨g,ha⟩
    obtain ⟨w,hw⟩ := ih (Nat.pos_of_ne_zero hz)
    rw [morphismIterate,pow_succ,pow_succ]
    exact ⟨w.comp g (iterate_over u _ hu k),Acts.comp w g _ hw ha⟩

theorem scalar_period {S : Set K} (hfin : S.Finite) (hcard : S.ncard ≤ 3)
    {b μ : K} (hb : b ≠ 0) (hm : μ ∈ S) (hn : μ ≠ 0)
    (h : ∀ t ∈ S, b*t ∈ S) : b^6 = 1 := by
  have mem (i : ℕ) : b^i * μ ∈ S := by
    induction i with
    | zero => simpa using hm
    | succ i ih => rw [pow_succ',mul_assoc]; exact h _ ih
  have notinj : ¬ Function.Injective (fun i : Fin 4 => b^i.val * μ) := by
    intro hi
    have he := Set.ncard_le_ncard_of_injOn _ (s := Set.univ) (t := S)
      (fun (i : Fin 4) _ => mem i.val) hi.injOn hfin
    simp at he
    omega
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp notinj
  have step (r s : ℕ) (hr : r < s) (hs : s < 4) (he : b^r * μ = b^s * μ) : b^6 = 1 := by
    have eq : b^(s-r) = 1 := by
      rw [pow_sub₀ b hb hr.le,← mul_right_cancel₀ hn he,mul_inv_cancel₀ (pow_ne_zero r hb)]
    have hd : s-r ∣ 6 := by
      rcases (by omega : s-r=1 ∨ s-r=2 ∨ s-r=3) with h|h|h <;> rw [h] <;> decide
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul,eq,one_pow]
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact step i j hh j.isLt he
  · exact step j i hh i.isLt he.symm

end DML.ProjectivePlane
