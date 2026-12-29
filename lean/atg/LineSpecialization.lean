module

public import WeightChart
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial

def restrictLine (K : Type) [Field K] : Poly K →ₐ[K] RatFunc K :=
  MvPolynomial.aeval ![1, RatFunc.X]

private def lineSub (K : Type) [Field K] : Poly K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![1, Polynomial.X]

private theorem restrict_eq (K : Type) [Field K] :
    restrictLine K = (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)).comp
      (lineSub K) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [restrictLine,lineSub, RatFunc.algebraMap_X]

theorem restrictLine_dvd {K : Type} [Field K] (P : Poly K)
    (hP : restrictLine K P = 0) : MvPolynomial.X (0 : Fin 2) - 1 ∣ P := by
  classical
  have hs : lineSub K P = 0 := by
    apply RatFunc.algebraMap_injective K
    have hh := hP
    rw [restrict_eq K] at hh
    simpa using hh
  let I : Ideal (Poly K) := Ideal.span {MvPolynomial.X (0 : Fin 2) - 1}
  let q : Poly K →ₐ[K] (Poly K ⧸ I) := Ideal.Quotient.mkₐ K I
  let e : Polynomial K →ₐ[K] Poly K := Polynomial.aeval (MvPolynomial.X 1)
  have hq : (q.comp e).comp (lineSub K) = q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change q (e (lineSub K (MvPolynomial.X 0))) = q (MvPolynomial.X 0)
      simp only [lineSub, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_one]
      change (Ideal.Quotient.mk I) 1 = (Ideal.Quotient.mk I) (MvPolynomial.X 0)
      apply Ideal.Quotient.eq.mpr
      have hmem : MvPolynomial.X (0 : Fin 2) - 1 ∈ I := Ideal.subset_span (by simp)
      simpa only [neg_sub] using I.neg_mem hmem
    · simp [q,e,lineSub]
  have hh : q P = 0 := by
    rw [← hq]
    change q (e (lineSub K P)) = 0
    rw [hs,map_zero,map_zero]
  change (Ideal.Quotient.mk I) P = 0 at hh
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh)

end DML.Eigen
