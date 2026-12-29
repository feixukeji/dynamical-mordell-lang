module
public import TriangleJets
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public noncomputable section
namespace DML.Eigen

def jet (K : Type) [Field K] (k : ℕ) :
    MvPolynomial (Fin 2) K →ₗ[K] (Triangle k → K) where
  toFun P t := P.coeff (triangleExponent t)
  map_add' P Q := by ext t; simp
  map_smul' c P := by ext t; simp

set_option backward.isDefEq.respectTransparency false in
private theorem eval_pow_dvd_of_coeff {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (k : ℕ) (P : MvPolynomial (Fin 2) K)
    (h : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < k → P.coeff d = 0)
    (x y a : A) (hx : a ∣ x) (hy : a ∣ y) :
    a^k ∣ MvPolynomial.aeval ![x,y] P := by
  classical
  rw [P.as_sum, map_sum]
  apply Finset.dvd_sum
  intro d hd
  have hdeg : k ≤ d 0 + d 1 := by
    by_contra! hh
    exact (MvPolynomial.mem_support_iff.mp hd) (h d hh)
  have hpow : a^k ∣ x^(d 0) * y^(d 1) := by
    apply (pow_dvd_pow a hdeg).trans
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _)
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two]
  exact dvd_mul_of_dvd_right hpow _

set_option backward.isDefEq.respectTransparency false in
theorem eval_pow_dvd_of_jet {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (k : ℕ) (P : MvPolynomial (Fin 2) K) (hP : jet K k P = 0)
    (x y a : A) (hx : a ∣ x) (hy : a ∣ y) :
    a^k ∣ MvPolynomial.aeval ![x,y] P := by
  apply eval_pow_dvd_of_coeff k P _ x y a hx hy
  intro d hd
  have h0 : d 0 < k := by omega
  have h1 : d 1 < k - d 0 := by omega
  let t : Triangle k := ⟨⟨d 0,h0⟩,⟨d 1,h1⟩⟩
  have he : triangleExponent t = d := by
    ext i
    fin_cases i <;> simp [triangleExponent, t, Finsupp.add_apply]
  have hh := congrFun hP t
  change P.coeff (triangleExponent t) = 0 at hh
  rwa [he] at hh


end DML.Eigen
