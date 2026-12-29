module

public import PrimeSlope
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

theorem unit_poly_constant {K : Type} [Field K] (T : Poly K) (h : IsUnit T) :
    ∃ c : K, c ≠ 0 ∧ T = C c := by
  obtain ⟨c,hc,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
  exact ⟨c,hc.ne_zero,he⟩

theorem prime_power_factor {K : Type} [Field K] (P : Poly K) (hp : Prime P)
    (T : Poly K) (ht : T ≠ 0) :
    ∃ k : ℕ, ∃ R : Poly K, T = P^k*R ∧ ¬ P ∣ R := by
  obtain ⟨R,hR,hn⟩ := (FiniteMultiplicity.of_prime_left hp ht).exists_eq_pow_mul_and_not_dvd
  exact ⟨multiplicity P T,R,hR,hn⟩

set_option backward.isDefEq.respectTransparency false in
theorem slope_away {K F : Type} [Field K] [Field F] [Algebra K F]
    {z : Fin 2 → F} {V : AddValuation F (WithTop ℤ)} {s : ℝ} (_hs : 0 < s)
    (hv : ∀ c : K, c ≠ 0 → V (algebraMap K F c) = 0) (P : Poly K)
    (h : ∀ Q : Poly K, Prime Q → ¬ P ∣ Q → ∃ j : ℤ,
      V (aeval z Q) = ↑j ∧ (j:ℝ) ≤ s*Q.totalDegree)
    (T : Poly K) (hn : ¬ P ∣ T) :
    ∃ j : ℤ, V (aeval z T) = ↑j ∧ (j:ℝ) ≤ s*T.totalDegree := by
  induction T using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn (dvd_zero P)).elim
  | h₂ T ht =>
    obtain ⟨c,hc,he⟩ := unit_poly_constant T ht
    refine ⟨0,?_,?_⟩
    · rw [he,aeval_C,hv c hc]
      rfl
    · rw [he,totalDegree_C]
      simp
  | h₃ T Q ht hq ih =>
    have hnq : ¬ P ∣ Q := fun hh => hn (hh.trans (dvd_mul_right _ _))
    have hnt : ¬ P ∣ T := fun hh => hn (hh.trans (dvd_mul_left _ _))
    obtain ⟨i,hi,hi'⟩ := ih hnt
    obtain ⟨j,hj,hj'⟩ := h Q hq hnq
    refine ⟨j+i,?_,?_⟩
    · rw [map_mul,V.map_mul,hj,hi,WithTop.coe_add]
    · rw [totalDegree_mul_of_isDomain hq.ne_zero ht, Nat.cast_add, mul_add, Int.cast_add]
      exact add_le_add hj' hi'

end DML.Eigen
