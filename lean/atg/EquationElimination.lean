module

public import PolarizedHeight
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! Simultaneous elimination for two systems with the same solution
space. The pivot row need not be the same in the two systems. -/
@[expose] public noncomputable section
namespace DML.Equations
open OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} {F : Type} [Field F] {n : ℕ}

def Solves (A : ι → Fin n → F) (c : Fin n → F) : Prop :=
  ∀ i, ∑ j, c j * A i j = 0

def extend (x : F) (v : Fin n → F) : Fin (n+1) → F := Fin.cons x v

def first (A : ι → Fin (n+1) → F) (p : ι) (v : Fin n → F) : F :=
  -(∑ j, v j * A p j.succ) / A p 0

def eliminate (A : ι → Fin (n+1) → F) (p : ι) (i : ι) (j : Fin n) : F :=
  A i j.succ - A i 0 / A p 0 * A p j.succ

theorem row_iff (A : ι → Fin (n+1) → F) (p : ι) (hp : A p 0 ≠ 0)
    (x : F) (v : Fin n → F) :
    Solves A (extend x v) ↔ x = first A p v ∧ Solves (eliminate A p) v := by
  have row (i) : ∑ j, extend x v j * A i j = x * A i 0 + ∑ j, v j * A i j.succ := by
    rw [Fin.sum_univ_succ]
    simp only [extend,Fin.cons_zero,Fin.cons_succ]
  have elim (i) (he : x = first A p v) : ∑ j, v j * eliminate A p i j =
      ∑ j, extend x v j * A i j := by
    rw [row,he]
    simp only [eliminate,first,mul_sub,Finset.sum_sub_distrib]
    have h : ∑ j, v j * (A i 0 / A p 0 * A p j.succ) =
        A i 0 / A p 0 * ∑ j, v j * A p j.succ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm ..
    rw [h]
    field_simp
    ring
  constructor
  · intro h
    have e : x = first A p v := by
      have hz := h p
      rw [row] at hz
      exact (eq_div_iff hp).mpr (eq_neg_of_add_eq_zero_left hz)
    exact ⟨e,fun i => (elim i e).trans (h i)⟩
  · rintro ⟨e,h⟩ i
    exact (elim i e).symm.trans (h i)

theorem eliminate_iff (A : ι → Fin (n+1) → F) (p : ι) (hp : A p 0 ≠ 0)
    (v : Fin n → F) :
    Solves (eliminate A p) v ↔ ∃ x, Solves A (extend x v) :=
  ⟨fun h => ⟨_,(row_iff A p hp _ v).mpr ⟨rfl,h⟩⟩,
    fun ⟨x,h⟩ => ((row_iff A p hp x v).mp h).2⟩

theorem free_column (A : ι → Fin (n+1) → F) :
    Solves A (extend 1 0) ↔ ∀ i, A i 0 = 0 := by
  simp only [Solves,Fin.sum_univ_succ,extend,Fin.cons_zero,Fin.cons_succ,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero,one_mul,add_zero]

theorem eliminate_nonzero (A : ι → Fin (n+1) → F) (p : ι) (hp : A p 0 ≠ 0)
    (c : Fin (n+1) → F) (hc : c ≠ 0) (hs : Solves A c) :
    ∃ v : Fin n → F, v ≠ 0 ∧ Solves (eliminate A p) v := by
  have he : extend (c 0) (Fin.tail c) = c := Fin.cons_self_tail c
  obtain ⟨h₁,h₂⟩ := (row_iff A p hp (c 0) (Fin.tail c)).mp (he.symm ▸ hs)
  refine ⟨_,fun hz => hc ?_,h₂⟩
  rw [hz] at h₁ he
  simp [first] at h₁
  rw [← he,h₁]
  funext i
  cases i using Fin.cases <;> simp [extend]

variable {K : Type} [Field K] (σ : K →+* F)
def liftRows (A : ι → Fin n → K) (i : ι) (j : Fin n) := σ (A i j)

theorem lift_eliminate (A : ι → Fin (n+1) → K) (p : ι) :
    liftRows σ (eliminate A p) = eliminate (liftRows σ A) p := by
  funext i j
  simp only [liftRows,eliminate,map_sub,map_mul,map_div₀]

theorem lift_first (A : ι → Fin (n+1) → K) (p : ι) (c : Fin n → K) :
    σ (first A p c) = first (liftRows σ A) p (σ ∘ c) := by
  simp only [first,liftRows,Function.comp_apply,map_div₀,map_neg,map_sum,map_mul]

theorem lift_extend (x : K) (v : Fin n → K) :
    σ ∘ extend x v = extend (σ x) (σ ∘ v) := by
  funext j
  cases j using Fin.cases <;> simp [extend]

end DML.Equations
