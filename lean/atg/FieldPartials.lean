/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.tauceti.
Authors: The Tau Ceti contributors

The private localization construction below is adapted from
TauCeti/RingTheory/Derivation/Localization.lean (extendOfIsLocalization).
Upstream revision 8da081f38942c3b2b4930ac863f772106d6ef9d8.
It is specialized here to the fraction-field application.
-/
module
public import WeightChart
public import ChartGeneration
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module

@[expose] public noncomputable section
namespace DML.Eigen

open scoped KaehlerDifferential

private noncomputable def extendFraction {k R F : Type} [CommRing k] [CommRing R]
    [CommRing F] [Algebra k R] [Algebra R F] [Algebra k F] [IsScalarTower k R F]
    [IsFractionRing R F] (D : Derivation k R F) : Derivation k F F := by
  let S := nonZeroDivisors R
  haveI := IsScalarTower.to₁₃₄ k R F F
  letI := isLocalizedModule_id S F F
  let f := IsLocalizedModule.lift S (KaehlerDifferential.map k k R F) D.liftKaehlerDifferential
    (IsLocalizedModule.map_units (LinearMap.id : F →ₗ[R] F))
  exact (f.extendScalarsOfIsLocalization S F).compDer (KaehlerDifferential.D k F)

private theorem extendFraction_apply {k R F : Type} [CommRing k] [CommRing R]
    [CommRing F] [Algebra k R] [Algebra R F] [Algebra k F] [IsScalarTower k R F]
    [IsFractionRing R F] (D : Derivation k R F) (r : R) :
    extendFraction D (algebraMap R F r) = D r := by
  simp [extendFraction]
  rw [← KaehlerDifferential.map_D k k R F]
  simp [-KaehlerDifferential.map_D]


set_option backward.isDefEq.respectTransparency false in
theorem field_partials {K F : Type} [Field K] [Field F] [Algebra K F]
    (z : Fin 2 → F) (hi : Function.Injective (MvPolynomial.aeval z : Poly K →ₐ[K] F))
    (hg : IntermediateField.adjoin K ({z 0,z 1} : Set F) = ⊤) :
    ∃ D : Fin 2 → Derivation K F F, ∀ i j, D i (z j) = if i = j then 1 else 0 := by
  classical
  let φ := (MvPolynomial.aeval z : Poly K →ₐ[K] F).toRingHom
  let _ : Algebra (Poly K) F := φ.toAlgebra
  have : IsScalarTower K (Poly K) F := IsScalarTower.of_algebraMap_eq (by
    intro k
    change algebraMap K F k = (MvPolynomial.aeval z : Poly K →ₐ[K] F) (MvPolynomial.C k)
    simp)
  have : FaithfulSMul (Poly K) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : IsFractionRing (Poly K) F := IsFractionRing.of_field _ _ (by
    intro r
    exact rational_expression z hg r)
  let D (i : Fin 2) : Derivation K F F :=
    extendFraction ((Algebra.linearMap (Poly K) F).compDer (MvPolynomial.pderiv i))
  refine ⟨D, ?_⟩
  intro i j
  have hz : algebraMap (Poly K) F (MvPolynomial.X j) = z j := MvPolynomial.aeval_X z j
  rw [← hz]
  change extendFraction _ _ = _
  rw [extendFraction_apply]
  change algebraMap (Poly K) F ((MvPolynomial.pderiv i) (MvPolynomial.X j)) = _
  rw [MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

end DML.Eigen
