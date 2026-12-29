module
public import PlaneCluster

@[expose] public noncomputable section
namespace DML.Eigen

set_option backward.isDefEq.respectTransparency false in
theorem valuation_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    (z : Fin 2 → F) (V : AddValuation F (WithTop ℤ))
    (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0)
    (hz : ∀ i, 0 ≤ V (z i)) (P Q : Poly K) (N : ℕ)
    (hP : (↑(N : ℤ) : WithTop ℤ) ≤ V (MvPolynomial.aeval z P))
    (hQ : (↑(N : ℤ) : WithTop ℤ) ≤ V (MvPolynomial.aeval z Q)) :
    ∀ n : ℕ, ∀ R : Poly K, R ∈ (Ideal.span {P,Q})^n →
      (↑((n*N : ℕ) : ℤ) : WithTop ℤ) ≤ V (MvPolynomial.aeval z R) := by
  classical
  have hnon (R : Poly K) : 0 ≤ V (MvPolynomial.aeval z R) := chart_nonnegative hv hz R
  have hbase (R : Poly K) (hR : R ∈ Ideal.span {P,Q}) :
      (↑(N : ℤ) : WithTop ℤ) ≤ V (MvPolynomial.aeval z R) := by
    induction hR using Submodule.span_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · subst x; exact hP
      · have hx' : x = Q := Set.mem_singleton_iff.mp hx
        subst x; exact hQ
    | zero => simp
    | add x y hx hy ihx ihy =>
      rw [map_add]
      exact (le_min ihx ihy).trans (V.map_add _ _)
    | smul c x hx ih =>
      change _ ≤ V (MvPolynomial.aeval z (c*x))
      rw [map_mul, V.map_mul]
      exact (le_add_of_nonneg_left (hnon c)).trans (add_le_add_right ih _)
  intro n
  induction n with
  | zero =>
    intro R _
    simpa using hnon R
  | succ n ih =>
    intro R hR
    rw [pow_succ] at hR
    refine Submodule.mul_induction_on hR ?_ ?_
    · intro x hx y hy
      rw [map_mul, V.map_mul, Nat.succ_mul, Nat.cast_add, WithTop.coe_add]
      exact add_le_add (ih x hx) (hbase y hy)
    · intro x y hx hy
      rw [map_add]
      exact (le_min hx hy).trans (V.map_add _ _)

end DML.Eigen
