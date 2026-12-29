module

public import DML.LocalReturn
public import DML.Dense
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Padics.RingHoms

/-! The finite affine reduction step of Lemma 4.2. Affine maps are written
in homogeneous coordinates, allowing a constant coordinate equal to 1. -/
@[expose] public section
namespace DML.Local
open Function Filter Matrix
open scoped Topology

variable {K R X ι : Type*} [NormedField K] [CommRing R] {v : ι → X → K}

theorem Expr.sum {α : Type*} (s : Finset α) (F : α → X → K) (hf : ∀ i, Expr v (F i)) :
    Expr v (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _ (by simp)
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

theorem Expr.comp {h : X → K} (hh : Expr v h) {G : X → X}
    (hg : ∀ i, Expr v (fun x => v i (G x))) : Expr v (fun x => h (G x)) := by
  induction hh with
  | const a ha => exact .const a ha
  | coord i => exact hg i
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | lim s _ hs ih => exact .lim (fun n x => s n (G x)) ih (fun x => hs (G x))

variable [Fintype ι] [DecidableEq ι]

/-- The nonlinear part of an iterate still has a prescribed integral factor. -/
theorem lift_iterate {d : K} (hd : ‖d‖ ≤ 1) (φ : R →+* K) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    (A : Matrix ι ι R) (G : X → X) (H : ι → X → K)
    (hH : ∀ i, Expr v (H i)) (hG : ∀ i x,
      v i (G x) = (∑ j, φ (A i j) * v j x) + d * H i x) (n : ℕ) :
    ∀ i, ∃ h, Expr v h ∧ ∀ x, v i (G^[n] x) =
      (∑ j, φ ((A^n) i j) * v j x) + d * h x := by
  have hg (i : ι) : Expr v (fun x => v i (G x)) := by
    simp_rw [hG]
    exact (Expr.sum _ (fun j x => φ (A i j) * v j x)
      (fun j => (Expr.const _ (hφ _)).mul (.coord j))).add ((Expr.const _ hd).mul (hH i))
  induction n with
  | zero =>
    intro i
    exact ⟨fun _ => 0,.const _ (by simp),fun x => by simp [Matrix.one_apply,ite_mul]⟩
  | succ n ih =>
    intro i
    obtain ⟨h,hh,he⟩ := ih i
    refine ⟨fun x => (∑ j, φ ((A^n) i j) * H j x) + h (G x),
      (Expr.sum _ (fun j x => φ ((A^n) i j) * H j x)
        (fun j => (Expr.const _ (hφ _)).mul (hH j))).add (hh.comp hg),fun x => ?_⟩
    rw [iterate_succ_apply,he,pow_succ, mul_add d,← add_assoc]
    simp_rw [hG,mul_add,Finset.sum_add_distrib]
    apply congrArg (fun a => a + d * h (G x))
    apply congrArg₂ (· + ·)
    · simp_rw [Matrix.mul_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CharZero K]

theorem cycle_dml (hp : 2 < p) (hv : ∀ i x, ‖v i x‖ ≤ 1)
    (φ : R →+* K) (hφ : ∀ c, ‖φ c‖ ≤ 1)
    {k : Type*} [CommRing k] [Finite k] (red : R →+* k)
    (hker : ∀ b, red b = 0 → (p : R) ∣ b)
    (A : Matrix ι ι R) (ha : IsUnit (A.map red))
    (G : X → X) (H : ι → X → K) (hH : ∀ i, Expr v (H i))
    (hG : ∀ i x, v i (G x) = (∑ j, φ (A i j) * v j x) + (p : K) * H i x)
    (x : X) {Y : Set X} {α : Type*} (T : α → X → K) (hT : ∀ a, Expr v (T a))
    (hy : ∀ n : ℕ, G^[n] x ∈ Y ↔ ∀ a, T a (G^[n] x) = 0) : Visits G x Y := by
  obtain ⟨n,hn,hr⟩ := ha.isOfFinOrder.exists_pow_eq_one
  have hd (i j : ι) : ∃ b : R, (A^n) i j - (1 : Matrix ι ι R) i j = (p : R) * b := by
    apply hker
    rw [map_sub,sub_eq_zero]
    have eq : red.mapMatrix (A^n) = red.mapMatrix (1 : Matrix ι ι R) := by
      rw [map_pow,map_one]; exact hr
    exact congrArg (fun M : Matrix ι ι k => M i j) eq
  choose B hB using hd
  choose F hF he using lift_iterate (IsUltrametricDist.norm_natCast_le_one K p) φ hφ A G H hH hG n
  let J := fun (i : ι) x => (∑ j, φ (B i j) * v j x) + F i x
  have hJ (i : ι) : Expr v (J i) := (Expr.sum _ (fun j x => φ (B i j) * v j x)
    (fun j => (Expr.const _ (hφ _)).mul (.coord j))).add (hF i)
  have hj (i : ι) (z : X) : v i (G^[n] z) = v i z + (p : K) * J i z := by
    rw [he]
    have hcoef (j : ι) : φ ((A^n) i j) =
        φ ((1 : Matrix ι ι R) i j) + (p : K) * φ (B i j) := by
      rw [sub_eq_iff_eq_add'.mp (hB i j),map_add,map_mul,map_natCast]
    simp_rw [hcoef,add_mul,Finset.sum_add_distrib]
    simp [Matrix.one_apply,ite_mul,J,mul_add,Finset.mul_sum,mul_assoc,add_assoc]
  apply Visits.of_classes hn
  intro i
  apply return_dml hp hv J hJ hj _ T hT
  intro m
  rw [ap_apply]
  exact hy _

theorem ker_padic (b : ℤ_[p]) (hb : PadicInt.toZMod b = 0) : (p : ℤ_[p]) ∣ b := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
  exact hb

end DML.Local
