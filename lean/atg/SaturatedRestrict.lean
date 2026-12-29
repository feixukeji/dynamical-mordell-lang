module

public import LineSpecialization
public import ClusterSeries
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

def Saturated {K F : Type} [Field K] [Field F] [Algebra K F]
    (z : Fin 2 → F) (V : AddValuation F (WithTop ℤ)) (s k : ℕ) (P : Poly K) : Prop :=
  P.totalDegree ≤ k ∧ (↑((s*k : ℕ) : ℤ) : WithTop ℤ) ≤ V (MvPolynomial.aeval z P)

namespace Saturated

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {z : Fin 2 → F} {V : AddValuation F (WithTop ℤ)} {s k l : ℕ} {P Q : Poly K}

theorem add (hP : Saturated z V s k P) (hQ : Saturated z V s k Q) :
    Saturated z V s k (P+Q) := by
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hP.1 hQ.1), ?_⟩
  rw [map_add]
  exact (le_min hP.2 hQ.2).trans (V.map_add _ _)

theorem sub (hP : Saturated z V s k P) (hQ : Saturated z V s k Q) :
    Saturated z V s k (P-Q) := by
  refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le hP.1 hQ.1), ?_⟩
  rw [map_sub]
  exact (le_min hP.2 hQ.2).trans (V.map_sub _ _)

theorem mul (hP : Saturated z V s k P) (hQ : Saturated z V s l Q) :
    Saturated z V s (k+l) (P*Q) := by
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  rw [map_mul,V.map_mul,Nat.mul_add, Nat.cast_add, WithTop.coe_add]
  exact add_le_add hP.2 hQ.2

end Saturated

theorem saturated_C {K F : Type} [Field K] [Field F] [Algebra K F]
    (z : Fin 2 → F) (V : AddValuation F (WithTop ℤ)) (s : ℕ)
    (trivial : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0) (c : K) :
    Saturated z V s 0 (MvPolynomial.C c) := by
  refine ⟨by simp, ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  · simp [trivial c hc]

theorem aeval_ne_zero_of_slopeBound {K F : Type} [Field K] [Field F] [Algebra K F]
    {z : Fin 2 → F} {V : AddValuation F (WithTop ℤ)} {s : ℝ}
    (hb : SlopeBound K z V s) {P : Poly K} (hP : P ≠ 0) :
    MvPolynomial.aeval z P ≠ 0 := by
  intro he
  obtain ⟨j,hj⟩ := exists_nat_gt (s * (P.totalDegree : ℝ))
  have hh := hb P hP j (by rw [he,V.map_zero]; exact le_top)
  exact hj.not_ge hh

private theorem degree_X0_sub_one (K : Type) [Field K] :
    (MvPolynomial.X (0 : Fin 2) - 1 : Poly K).totalDegree = 1 := by
  have hu := MvPolynomial.totalDegree_sub (MvPolynomial.X (0 : Fin 2) : Poly K) 1
  have hl := MvPolynomial.totalDegree_add (MvPolynomial.X (0 : Fin 2) - 1 : Poly K) 1
  rw [sub_add_cancel,MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_one] at hl
  rw [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_one] at hu
  omega

theorem saturated_zero_of_restrictLine {K F : Type} [Field K] [Field F] [Algebra K F]
    {z : Fin 2 → F} {V : AddValuation F (WithTop ℤ)} {s k : ℕ} {P : Poly K}
    (hs : 0 < s) (hb : SlopeBound K z V (s : ℝ)) (hx : 0 < V (z 0))
    (hP : Saturated z V s k P) (he : restrictLine K P = 0) : P = 0 := by
  by_contra hp
  obtain ⟨Q,hQ⟩ := restrictLine_dvd P he
  have hX : (MvPolynomial.X (0 : Fin 2) - 1 : Poly K) ≠ 0 := by
    intro hh
    have hd := degree_X0_sub_one K
    rw [hh,MvPolynomial.totalDegree_zero] at hd
    exact Nat.zero_ne_one hd
  have hQ0 : Q ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at hQ
    exact hp hQ
  have hdQ : Q.totalDegree + 1 ≤ k := by
    have hd := hP.1
    rw [hQ,MvPolynomial.totalDegree_mul_of_isDomain hX hQ0,degree_X0_sub_one] at hd
    omega
  have hvX : V (MvPolynomial.aeval z (MvPolynomial.X (0 : Fin 2) - 1 : Poly K)) = 0 := by
    rw [map_sub,MvPolynomial.aeval_X,map_one,V.map_sub_eq_of_lt_right]
    · exact V.map_one
    · simpa using hx
  have hvQ : (↑((s*k : ℕ) : ℤ) : WithTop ℤ) ≤ V (MvPolynomial.aeval z Q) := by
    have hv := hP.2
    rw [hQ,map_mul,V.map_mul,hvX,zero_add] at hv
    exact hv
  have hh := hb Q hQ0 (s*k) hvQ
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hd' : (Q.totalDegree : ℝ) < k := by exact_mod_cast (show Q.totalDegree < k by omega)
  push_cast at hh
  nlinarith only [hh, mul_lt_mul_of_pos_left hd' hs']

end DML.Eigen
