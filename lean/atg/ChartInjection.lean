module
public import FieldPartials
public import ExceptionalOrder

@[expose] public noncomputable section
namespace DML.Eigen
open Polynomial

set_option backward.isDefEq.respectTransparency false in
theorem chart_injective {K F : Type} [Field K] [Field F] [Algebra K F]
    (V : AddValuation F (WithTop ℤ)) (r t : F) (ht : V t = 1)
    (hr : ∀ P : Polynomial K, P ≠ 0 → V (Polynomial.aeval r P) = 0) :
    Function.Injective (MvPolynomial.aeval ![r,t] : Poly K →ₐ[K] F) := by
  classical
  let χ : Poly K →ₐ[K] Polynomial (Polynomial K) :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  let ψ : Polynomial (Polynomial K) →+* Poly K :=
    Polynomial.eval₂RingHom (Polynomial.aeval (MvPolynomial.X 0)).toRingHom
      (MvPolynomial.X 1)
  have hleft : ψ.comp χ.toRingHom = RingHom.id (Poly K) := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [χ, ψ]
    · intro i
      fin_cases i <;> simp [χ, ψ]
  have hχ : Function.Injective χ := by
    apply Function.LeftInverse.injective (g := fun p => ψ p)
    intro p
    exact DFunLike.congr_fun hleft p
  have he : (evaluateChart (K := K) r t).comp χ.toRingHom =
      (MvPolynomial.aeval ![r,t] : Poly K →ₐ[K] F).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [χ, evaluateChart]
    · intro i
      fin_cases i <;> simp [χ, evaluateChart]
  have hinj := (evaluateChart_injective V t r ht hr).comp hχ
  intro p q hpq
  apply hinj
  change ((evaluateChart (K := K) r t).comp χ.toRingHom) p =
    ((evaluateChart (K := K) r t).comp χ.toRingHom) q
  rw [he]
  exact hpq

end DML.Eigen
