module

public import BinaryPullback
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial

set_option backward.isDefEq.respectTransparency false in
theorem binaryEval_relPrime {K : Type} [Field K] (p q : Polynomial K)
    (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsCoprime p q)
    (A B : Form K) (hAB : IsRelPrime A B) :
    IsRelPrime (binaryEval p (max p.natDegree q.natDegree) A B)
      (binaryEval q (max p.natDegree q.natDegree) A B) := by
  classical
  let e := max p.natDegree q.natDegree
  let S := binaryEval p e A B
  let T := binaryEval q e A B
  have hn (d : Form K) (hd : Prime d) (hs : d ∣ S) (ht : d ∣ T) : False := by
    let I := Ideal.span ({d} : Set (Form K))
    have : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hd
    let G := Form K ⧸ I
    let F := FractionRing G
    let ψ : Form K →ₐ[K] F := (IsScalarTower.toAlgHom K G F).comp (Ideal.Quotient.mkₐ K I)
    have hker (a : Form K) : ψ a = 0 ↔ d ∣ a := by
      change (algebraMap G F) ((Ideal.Quotient.mk I) a) = 0 ↔ _
      rw [map_eq_zero_iff _ (IsFractionRing.injective G F),
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton
    have hab : ψ A ≠ 0 ∨ ψ B ≠ 0 := by
      by_contra! hh
      exact hd.not_isUnit (hAB ((hker A).mp hh.1) ((hker B).mp hh.2))
    apply binaryEval_not_both_zero p q hp hq hc (ψ A) (ψ B) hab
    constructor
    · rw [← binaryEval_map]
      exact (hker S).mpr hs
    · rw [← binaryEval_map]
      exact (hker T).mpr ht
  have hn' : S ≠ 0 ∨ T ≠ 0 := by
    by_contra! hh
    exact hn (X 0) X_prime (by rw [hh.1]; exact dvd_zero _)
      (by rw [hh.2]; exact dvd_zero _)
  change IsRelPrime S T
  rcases hn' with hs | ht
  · apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hs).mpr
    intro d hd hd' hprime
    exact hn d hprime hd hd'
  · apply IsRelPrime.symm
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ht).mpr
    intro d hd hd' hprime
    exact hn d hprime hd' hd

end DML.ProjectivePlane
