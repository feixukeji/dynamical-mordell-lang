module
public import ChartCriterion
public import TowerCoordinates

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open DML.Eigen MvPolynomial Set
attribute [local instance] integral

private theorem pair_independent {K F : Type} [Field K] [Field F] [Algebra K F]
    (a b : F) (hgen : IntermediateField.adjoin K ({a,b} : Set F) = ⊤)
    (hl : Cardinal.mk (Fin 2) ≤ Algebra.trdeg K F) :
    Function.Injective (aeval ![a,b] : Poly K →ₐ[K] F) := by
  classical
  have hr : Set.range (![a,b] : Fin 2 → F) = {a,b} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | h)
      · exact ⟨0,rfl⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  have : Algebra.IsAlgebraic (↥(Algebra.adjoin K (Set.range (![a,b] : Fin 2 → F)))) F := by
    rw [hr]
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [hgen]
    infer_instance
  exact algebraicIndependent_iff_injective_aeval.mp
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K
      (![a,b] : Fin 2 → F) hl).1

theorem exceptional_injection {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {u : Axes K} {x y : (space K).Fn}
    (path : ChartPath K x y (u.coords 0) (u.coords 1)) :
    y ≠ 0 ∧ Function.Injective (evaluateChart (K := K) (x/y) y) := by
  classical
  have := integral K
  let := (base K).spFn.toAlgebra
  have hi : AlgebraicIndependent K (chartCoordinate K u.i u.e) :=
    algebraicIndependent_iff_injective_aeval.mpr (chartCoordinate_injective K u.i u.e)
  have hl : Cardinal.mk (Fin 2) ≤ Algebra.trdeg K (space K).Fn :=
    hi.cardinalMk_le_trdeg
  have hg := adjoin_along_path path u.coords_adjoin
  have hxy := pair_independent x y hg hl
  have hy : y ≠ 0 := by
    intro hy
    have he : (aeval ![x,y] : Poly K →ₐ[K] (space K).Fn) (X 1) =
        (aeval ![x,y] : Poly K →ₐ[K] (space K).Fn) 0 := by simp [hy]
    have := hxy he
    exact (X_ne_zero (R := K) (1 : Fin 2)) this
  have hg' : IntermediateField.adjoin K ({x/y,y} : Set (space K).Fn) = ⊤ := by
    let L := IntermediateField.adjoin K ({x/y,y} : Set (space K).Fn)
    have h₁ : x/y ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
    have h₂ : y ∈ L := IntermediateField.subset_adjoin _ _ (by simp)
    have hx : x ∈ L := by
      simpa [hy] using L.mul_mem h₁ h₂
    apply top_unique
    rw [← hg]
    exact IntermediateField.adjoin_le_iff.mpr (by simpa using Set.pair_subset hx h₂)
  have hrat := pair_independent (x/y) y hg' hl
  let χ : Poly K →ₐ[K] Polynomial (Polynomial K) :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hs : Function.Surjective χ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      exact ⟨a+b,by rw [map_add,ha,hb]⟩
    | monomial n a =>
      have hc (a : Polynomial K) : ∃ b : Poly K, χ b = Polynomial.C a := by
        induction a using Polynomial.induction_on' with
        | add p q hp hq =>
          obtain ⟨b,hb⟩ := hp
          obtain ⟨c,hc⟩ := hq
          exact ⟨b+c,by rw [map_add,hb,hc,map_add]⟩
        | monomial n a =>
          refine ⟨C a * X 0 ^ n,?_⟩
          simp [χ, ← Polynomial.C_mul_X_pow_eq_monomial]
      obtain ⟨b,hb⟩ := hc a
      refine ⟨b * X 1 ^ n,?_⟩
      rw [map_mul, map_pow, hb]
      simp [χ, ← Polynomial.C_mul_X_pow_eq_monomial]
  have he : (evaluateChart (K := K) (x/y) y).comp χ.toRingHom =
      (aeval ![x/y,y] : Poly K →ₐ[K] (space K).Fn).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [χ, evaluateChart]
    · intro i
      fin_cases i <;> simp [χ, evaluateChart]
  refine ⟨hy,?_⟩
  intro a b hab
  obtain ⟨p,rfl⟩ := hs a
  obtain ⟨q,rfl⟩ := hs b
  apply congrArg χ
  apply hrat
  have hp := DFunLike.congr_fun he p
  have hq := DFunLike.congr_fun he q
  exact hp.symm.trans (hab.trans hq)

end DML.ProjectivePlane
