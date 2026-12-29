module

public import PlaneGeometry
public import WeightChart
public import Mathlib.AlgebraicGeometry.FunctionField
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

set_option maxHeartbeats 2000000

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory MvPolynomial Set
open OAI.NumberTheory.Transcendence DML.Eigen

def chartCoordinate (K : Type) [Field K] (i : Fin 3)
    (e : Fin 2 ≃ {j : Fin 3 // j ≠ i}) :
    letI := integral K
    Fin 2 → (space K).Fn :=
  letI := integral K
  fun j => (space K).atGen (PSpace.relX (Sp K) (e j).val) /
    (space K).atGen (PSpace.relX (Sp K) i)

set_option backward.isDefEq.respectTransparency false in
private theorem chart_coordinate_spec (K : Type) [Field K] (i : Fin 3)
    (e : Fin 2 ≃ {j : Fin 3 // j ≠ i}) :
    letI := integral K
    letI := (base K).spFn.toAlgebra
    Function.Injective (aeval (chartCoordinate K i e) : Poly K →ₐ[K] (space K).Fn) ∧
      ∀ r : (space K).Fn, ∃ a b : Poly K, r =
        aeval (chartCoordinate K i e) a / aeval (chartCoordinate K i e) b := by
  classical
  have := integral K
  let := (base K).spFn.toAlgebra
  let X := space K
  have : AlgebraicGeometry.IsIntegral X := integral K
  let U := PSpace.relChart (Sp K) i
  have : Nonempty U := (PSpace.isIrreducible_relChart (Sp K) i).nonempty.to_subtype
  have hU : IsAffineOpen U := PSpace.isAffineOpen_relChart (Sp K) i
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))
  let : Algebra Γ(X,U) X.Fn := (X.germToFunctionField U).hom.toAlgebra
  have : IsFractionRing Γ(X,U) X.Fn :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  let E : Poly K ≃+* Γ(X,U) :=
    (MvPolynomial.renameEquiv K e).toRingEquiv.trans (PSpace.relChartSpecEquiv (CommRingCat.of K) i)
  let J : Poly K →+* X.Fn := (algebraMap Γ(X,U) X.Fn).comp E.toRingHom
  have hJ : Function.Injective J := (IsFractionRing.injective Γ(X,U) X.Fn).comp E.injective
  have hC (c : K) : J (C c) = algebraMap K X.Fn c := by
    change (algebraMap Γ(X,U) X.Fn) (PSpace.relChartSpecEquiv (CommRingCat.of K) i
      ((renameEquiv K e) (C c))) = (base K).spFn c
    rw [renameEquiv_apply, rename_C, PSpace.relChartSpecEquiv_C]
    have he := Scheme.Hom.comp_germOs_appLE (base K)
      (show U ≤ (base K) ⁻¹ᵁ (⊤ : (Sp K).Opens) by simp) hη
    have hc := DFunLike.congr_fun he (Sp.global c)
    change (X.germToFunctionField U).hom _ = _
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hη]
    change (X.toFn (genericPoint X)) (X.germOs U (genericPoint X) hη _) = _
    rw [← (base K).toFn_spOs (genericPoint X) c]
    congr 1
    convert hc.symm using 1
    · rfl
    · change (base K).rawMap (Sp.raw c) (genericPoint X) = _
      rw [Scheme.Hom.rawMap_apply, Sp.raw_eq_germ]
      rfl
  have hX (j : Fin 2) : J (MvPolynomial.X j) = chartCoordinate K i e j := by
    change (algebraMap Γ(X,U) X.Fn) (PSpace.relChartSpecEquiv (CommRingCat.of K) i
      ((renameEquiv K e) (MvPolynomial.X j))) = _
    rw [renameEquiv_apply, rename_X, PSpace.relChartSpecEquiv_X]
    have he := PSpace.relX_mul_relRatio (Sp K) i (e j).val (genericPoint X) hη
    have he' := congrArg (X.toFn (genericPoint X)) he
    rw [map_mul, (PSpace.reg_relX (Sp K) i _).toFn,
      (PSpace.reg_relX (Sp K) (e j).val _).toFn] at he'
    have he'' : X.toFn (genericPoint X)
        (X.germOs U (genericPoint X) hη (PSpace.relRatio (Sp K) i (e j).val)) =
        (algebraMap Γ(X,U) X.Fn) (PSpace.relRatio (Sp K) i (e j).val) := by
      exact Scheme.algebraMap_germ_eq_germToFunctionField X hη _
    rw [he''] at he'
    have hc := ((PSpace.relO1 (Sp K) (Fin 3))).coeff_ne_zero (genericPoint X)
    have he''' : X.atGen (PSpace.relX (Sp K) i) *
        (algebraMap Γ(X,U) X.Fn) (PSpace.relRatio (Sp K) i (e j).val) =
        X.atGen (PSpace.relX (Sp K) (e j).val) := by
      apply mul_left_cancel₀ hc
      simpa only [mul_assoc] using he'
    have hne : X.atGen (PSpace.relX (Sp K) i) ≠ 0 :=
      (PSpace.reg_relX (Sp K) i (genericPoint X)).atGen_ne_zero
        ((PSpace.isUnit_relX (Sp K) i _).mpr hη)
    change _ = X.atGen (PSpace.relX (Sp K) (e j).val) / X.atGen (PSpace.relX (Sp K) i)
    exact (eq_div_iff hne).mpr (by simpa [mul_comm] using he''')
  have hje : J = (aeval (chartCoordinate K i e) : Poly K →ₐ[K] X.Fn).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa using hC c
    · intro j
      simpa using hX j
  refine ⟨?_,?_⟩
  · change Function.Injective (aeval (chartCoordinate K i e) : Poly K →ₐ[K] X.Fn)
    rw [hje] at hJ
    exact hJ
  · intro r
    obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective Γ(X,U) r
    refine ⟨E.symm a,E.symm b,?_⟩
    change r = (aeval (chartCoordinate K i e) : Poly K →ₐ[K] X.Fn) (E.symm a) /
      (aeval (chartCoordinate K i e) : Poly K →ₐ[K] X.Fn) (E.symm b)
    have hj (p : Poly K) : aeval (chartCoordinate K i e) p = (algebraMap Γ(X,U) X.Fn) (E p) :=
      (RingHom.congr_fun hje p).symm
    rw [hj,hj,E.apply_symm_apply,E.apply_symm_apply]
    exact hab.symm

theorem chartCoordinate_injective (K : Type) [Field K] (i : Fin 3)
    (e : Fin 2 ≃ {j : Fin 3 // j ≠ i}) :
    letI := integral K
    letI := (base K).spFn.toAlgebra
    Function.Injective (aeval (chartCoordinate K i e) : Poly K →ₐ[K] (space K).Fn) :=
  (chart_coordinate_spec K i e).1

theorem chartCoordinate_adjoin (K : Type) [Field K] (i : Fin 3)
    (e : Fin 2 ≃ {j : Fin 3 // j ≠ i}) :
    letI := integral K
    letI := (base K).spFn.toAlgebra
    IntermediateField.adjoin K ({chartCoordinate K i e 0,chartCoordinate K i e 1} : Set (space K).Fn) = ⊤ := by
  classical
  have := integral K
  let := (base K).spFn.toAlgebra
  have he : Set.range (chartCoordinate K i e) =
      {chartCoordinate K i e 0,chartCoordinate K i e 1} := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · intro hx
      rcases (Set.mem_insert_iff.mp hx) with hx | hx
      · exact ⟨0,hx.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp hx).symm⟩
  rw [← he]
  apply top_unique
  intro r _
  exact (IntermediateField.mem_adjoin_range_iff K _ r).mpr ((chart_coordinate_spec K i e).2 r)

end DML.ProjectivePlane
