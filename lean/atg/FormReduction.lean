module
public import AffineAxes
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open MvPolynomial Polynomial

private def scaleForm (K : Type) [CommSemiring K] :
    MvPolynomial (Fin 3) K →+* Polynomial (MvPolynomial (Fin 3) K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)

private theorem scale_X {K : Type} [CommSemiring K] (i : Fin 3) :
    scaleForm K (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) * Polynomial.X :=
  MvPolynomial.eval₂Hom_X' ..

private theorem scale_eval_one {K : Type} [CommSemiring K] (p : MvPolynomial (Fin 3) K) :
    Polynomial.eval 1 (scaleForm K p) = p := by
  have he : (Polynomial.evalRingHom 1).comp (scaleForm K) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [scaleForm]
    · intro i; simp [scale_X]
  exact DFunLike.congr_fun he p

private theorem scale_monomial {K : Type} [CommSemiring K]
    (m : Fin 3 →₀ ℕ) (c : K) :
    scaleForm K (MvPolynomial.monomial m c) =
      Polynomial.C (MvPolynomial.monomial m c) * Polynomial.X ^ m.degree := by
  classical
  rw [scaleForm, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow,
    MvPolynomial.monomial_eq, Finsupp.prod_pow, Finsupp.degree_eq_sum]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, RingHom.comp_apply,
    map_mul, map_pow, mul_pow, pow_add]
  ring

private theorem scale_homogeneous {K : Type} [CommSemiring K]
    {p : MvPolynomial (Fin 3) K} {n : ℕ} (hp : p.IsHomogeneous n) :
    scaleForm K p = Polynomial.C p * Polynomial.X ^ n := by
  classical
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ih iq =>
    rw [map_add, ih, iq, map_add, add_mul]
  | monomial m c hm =>
    have hm' : m.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hm
    rw [scale_monomial, hm']

private theorem scale_coeff_homogeneous {K : Type} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (n : ℕ) :
    ((scaleForm K p).coeff n).IsHomogeneous n := by
  classical
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    have hc : scaleForm K (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      simp [scaleForm]
    rw [hc, Polynomial.coeff_C]
    split_ifs with h
    · subst n
      exact MvPolynomial.isHomogeneous_C _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add]
    exact (hp n).add (hq n)
  | mul_X p i hp =>
    rw [map_mul, scale_X, ← mul_assoc]
    cases n with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    | succ n =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      exact (hp n).mul (MvPolynomial.isHomogeneous_X _ i)

private theorem scale_ne_zero {K : Type} [CommSemiring K]
    {p : MvPolynomial (Fin 3) K} (hp : p ≠ 0) : scaleForm K p ≠ 0 := by
  intro he
  apply hp
  simpa [he] using (scale_eval_one p).symm

private theorem homogeneous_of_scale {K : Type} [Field K]
    (p : MvPolynomial (Fin 3) K) (hp : p ≠ 0)
    (he : (scaleForm K p).natTrailingDegree = (scaleForm K p).natDegree) :
    p.IsHomogeneous p.totalDegree := by
  classical
  let f := scaleForm K p
  let m := f.natDegree
  have hf : f = Polynomial.monomial m (f.coeff m) := by
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_monomial]
    by_cases hj : m = j
    · subst j; simp
    · simp only [hj, ↓reduceIte]
      rcases lt_or_gt_of_ne hj with h | h
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt h
      · apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
        change j < (scaleForm K p).natTrailingDegree
        rw [he]
        exact h
  have hc : f.coeff m = p := by
    have hh := congrArg (Polynomial.eval 1) hf
    simpa [f, scale_eval_one] using hh.symm
  have hh := scale_coeff_homogeneous p m
  change (f.coeff m).IsHomogeneous m at hh
  rw [hc] at hh
  rwa [hh.totalDegree hp]

theorem homogeneous_factors {K : Type} [Field K]
    {p h a : MvPolynomial (Fin 3) K} {n : ℕ} (hp : p.IsHomogeneous n)
    (hp0 : p ≠ 0) (he : p = h*a) :
    h.IsHomogeneous h.totalDegree ∧ a.IsHomogeneous a.totalDegree := by
  classical
  have hh : h ≠ 0 := fun hz => hp0 (by rw [he,hz,zero_mul])
  have ha : a ≠ 0 := fun hz => hp0 (by rw [he,hz,mul_zero])
  have hsh := scale_ne_zero hh
  have hsa := scale_ne_zero ha
  have hsp : scaleForm K p = Polynomial.C p * Polynomial.X^n := scale_homogeneous hp
  have hdeg : (scaleForm K h).natDegree + (scaleForm K a).natDegree = n := by
    rw [← Polynomial.natDegree_mul hsh hsa, ← map_mul, ← he, hsp,
      Polynomial.natDegree_C_mul_X_pow _ _ hp0]
  have htr : (scaleForm K h).natTrailingDegree + (scaleForm K a).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul hsh hsa, ← map_mul, ← he, hsp,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.natTrailingDegree_monomial hp0]
  constructor
  · apply homogeneous_of_scale h hh
    have := (scaleForm K h).natTrailingDegree_le_natDegree
    have := (scaleForm K a).natTrailingDegree_le_natDegree
    omega
  · apply homogeneous_of_scale a ha
    have := (scaleForm K h).natTrailingDegree_le_natDegree
    have := (scaleForm K a).natTrailingDegree_le_natDegree
    omega

set_option backward.isDefEq.respectTransparency false in
theorem form_reduction {K : Type} [Field K] (n : ℕ) (P Q : Form K)
    (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n) (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∃ m k : ℕ, ∃ A B H : Form K, m+k=n ∧ A.IsHomogeneous m ∧
      B.IsHomogeneous m ∧ H.IsHomogeneous k ∧ IsRelPrime A B ∧ P=H*A ∧ Q=H*B := by
  classical
  obtain ⟨A,B,H,hab,hpa,hqb⟩ := UniqueFactorizationMonoid.exists_reduced_factors P hp Q
  have hpa' : P = H*A := hpa.symm
  have hqb' : Q = H*B := hqb.symm
  have hH : H ≠ 0 := fun hz => hp (by rw [hpa',hz,zero_mul])
  have hA : A ≠ 0 := fun hz => hp (by rw [hpa',hz,mul_zero])
  have hB : B ≠ 0 := fun hz => hq (by rw [hqb',hz,mul_zero])
  obtain ⟨hHom,hA'⟩ := homogeneous_factors hP hp hpa'
  obtain ⟨_,hB'⟩ := homogeneous_factors hQ hq hqb'
  have hd : H.totalDegree + A.totalDegree = n := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hH hA, ← hpa', hP.totalDegree hp]
  have hd' : H.totalDegree + B.totalDegree = n := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hH hB, ← hqb', hQ.totalDegree hq]
  have heq : B.totalDegree = A.totalDegree := by omega
  exact ⟨A.totalDegree,H.totalDegree,A,B,H,by omega,hA',heq ▸ hB',hHom,hab,hpa',hqb'⟩

end DML.ProjectivePlane
