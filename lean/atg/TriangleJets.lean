module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen

abbrev Triangle (k : ℕ) := Σ i : Fin k, Fin (k - i.val)

private theorem triangle_succ (k : ℕ) :
    Fintype.card (Triangle (k+1)) = (k+1) + Fintype.card (Triangle k) := by
  simp [Triangle, Fin.sum_univ_succ]

theorem triangle_card (k : ℕ) : 2 * Fintype.card (Triangle k) = k * (k+1) := by
  induction k with
  | zero => simp [Triangle]
  | succ k ih => rw [triangle_succ]; nlinarith

def triangleExponent {k : ℕ} (t : Triangle k) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 t.1.val + Finsupp.single 1 t.2.val

private theorem triangleExponent_injective (k : ℕ) : Function.Injective (triangleExponent (k := k)) := by
  intro ⟨i,j⟩ ⟨i',j'⟩ h
  have hi : i = i' := Fin.ext (by
    have hh := DFunLike.congr_fun h (0 : Fin 2)
    simpa [triangleExponent, Finsupp.single_apply] using hh)
  subst i'
  have hj : j = j' := Fin.ext (by
    have hh := DFunLike.congr_fun h (1 : Fin 2)
    simpa [triangleExponent, Finsupp.single_apply] using hh)
  subst j'
  rfl

def assemble (K : Type) [Field K] (k : ℕ) :
    (Triangle k → K) →ₗ[K] MvPolynomial (Fin 2) K where
  toFun p := ∑ t : Triangle k, MvPolynomial.monomial (triangleExponent t) (p t)
  map_add' p q := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.smul_sum, MvPolynomial.smul_monomial]

private theorem coeff_assemble (K : Type) [Field K] (k : ℕ) (p : Triangle k → K)
    (t : Triangle k) : (assemble K k p).coeff (triangleExponent t) = p t := by
  classical
  change (∑ s : Triangle k, MvPolynomial.monomial (triangleExponent s) (p s)).coeff
    (triangleExponent t) = _
  rw [MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_monomial, (triangleExponent_injective k).eq_iff]

theorem assemble_injective (K : Type) [Field K] (k : ℕ) :
    Function.Injective (assemble K k) := by
  intro p q h
  funext t
  have hh := congrArg (fun v : MvPolynomial (Fin 2) K => v.coeff (triangleExponent t)) h
  simpa only [coeff_assemble] using hh

private theorem triangleExponent_sum {k : ℕ} (t : Triangle k) :
    (triangleExponent t).sum (fun _ n => n) = t.1.val + t.2.val := by
  classical
  simp [triangleExponent, Finsupp.sum_add_index, Finsupp.sum_single_index]

theorem assemble_totalDegree (K : Type) [Field K] (k : ℕ) (p : Triangle k → K) :
    (assemble K k p).totalDegree ≤ k-1 := by
  classical
  change (∑ t : Triangle k, MvPolynomial.monomial (triangleExponent t) (p t)).totalDegree ≤ _
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro t _
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  change (triangleExponent t).sum (fun _ n => n) ≤ _
  rw [triangleExponent_sum]
  have hi := t.1.isLt
  have hj := t.2.isLt
  omega

end DML.Eigen
