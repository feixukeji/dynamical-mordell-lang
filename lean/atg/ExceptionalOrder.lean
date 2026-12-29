module

public import MonomialValues
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

@[expose] public noncomputable section
namespace DML.Eigen

def evaluateChart {K F : Type} [Field K] [Field F] [Algebra K F] (r u : F) :
    Polynomial (Polynomial K) →+* F :=
  Polynomial.eval₂RingHom (Polynomial.aeval r).toRingHom u

theorem value_evaluateChart {K F : Type} [Field K] [Field F] [Algebra K F]
    (V : AddValuation F (WithTop ℤ)) (u r : F) (hu : V u = 1)
    (hr : ∀ P : Polynomial K, P ≠ 0 → V (Polynomial.aeval r P) = 0)
    (Q : Polynomial (Polynomial K)) (hQ : Q ≠ 0) :
    V (evaluateChart (K := K) r u Q) = ↑(Q.natTrailingDegree : ℤ) := by
  classical
  let n := Q.natTrailingDegree
  have hn : n ∈ Q.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hQ
  let a := fun i : ℕ => evaluateChart (K := K) r u (Polynomial.C (Q.coeff i) * Polynomial.X ^ i)
  have ha (i : ℕ) (hi : i ∈ Q.support) : V (a i) = (i : ℤ) := by
    dsimp [a, evaluateChart]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      V.map_mul, V.map_pow, hu]
    change V (Polynomial.aeval r (Q.coeff i)) + i • (1 : WithTop ℤ) = _
    rw [hr _ (Polynomial.mem_support_iff.mp hi), zero_add]
    simp
  have he : evaluateChart (K := K) r u Q = ∑ i ∈ Q.support, a i := by
    conv_lhs => arg 2; rw [Q.as_sum_support_C_mul_X_pow]
    simp only [map_sum]
    rfl
  rw [he, ← Finset.sum_erase_add _ _ hn]
  have hlt : (↑(n : ℤ) : WithTop ℤ) < V (∑ i ∈ Q.support.erase n, a i) := by
    apply V.map_lt_sum' (WithTop.coe_lt_top _)
    intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    rw [ha i hi, WithTop.coe_lt_coe]
    have hle : n ≤ i := Polynomial.natTrailingDegree_le_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)
    exact_mod_cast lt_of_le_of_ne hle (Ne.symm hne)
  rw [add_comm, V.map_add_eq_of_lt_left (by rw [ha n hn]; exact hlt), ha n hn]

theorem trailingDegree_order {R : Type} [CommSemiring R] [Nontrivial R]
    (Q : Polynomial R) (hQ : Q ≠ 0) :
    (Polynomial.X ^ Q.natTrailingDegree ∣ Q) ∧
      ¬ (Polynomial.X ^ (Q.natTrailingDegree+1) ∣ Q) := by
  constructor
  · apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    by_contra hn
    exact (not_le_of_gt hi) (Polynomial.natTrailingDegree_le_of_ne_zero hn)
  · intro h
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ
      (Polynomial.X_pow_dvd_iff.mp h _ (Nat.lt_succ_self _))

theorem evaluateChart_injective {K F : Type} [Field K] [Field F] [Algebra K F]
    (V : AddValuation F (WithTop ℤ)) (u r : F) (hu : V u = 1)
    (hr : ∀ P : Polynomial K, P ≠ 0 → V (Polynomial.aeval r P) = 0) :
    Function.Injective (evaluateChart (K := K) r u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro Q h
  by_contra hQ
  have hv := value_evaluateChart V u r hu hr Q hQ
  rw [h, V.map_zero] at hv
  exact WithTop.top_ne_coe hv

end DML.Eigen
