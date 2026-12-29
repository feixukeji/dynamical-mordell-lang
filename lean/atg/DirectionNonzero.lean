/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.tauceti.
Authors: The Tau Ceti contributors

The fraction-field derivation extension below follows the construction in
TauCeti/RingTheory/Derivation/Localization.lean (extendOfIsLocalization),
revision 8da081f38942c3b2b4930ac863f772106d6ef9d8. The finite-transcendence
argument follows the adaptation in DML's DerivationSeparation.lean.
-/
module

public import FormDerivation
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open OAI.NumberTheory.Transcendence
open scoped KaehlerDifferential

private def extendDeriv {K R F : Type} [Field K] [CommRing R] [Field F]
    [Algebra K R] [Algebra R F] [Algebra K F] [IsScalarTower K R F] [IsFractionRing R F]
    (D : Derivation K R F) : Derivation K F F := by
  let S := nonZeroDivisors R
  haveI := IsScalarTower.to₁₃₄ K R F F
  letI := isLocalizedModule_id S F F
  let f := IsLocalizedModule.lift S (KaehlerDifferential.map K K R F) D.liftKaehlerDifferential
    (IsLocalizedModule.map_units (LinearMap.id : F →ₗ[R] F))
  exact (f.extendScalarsOfIsLocalization S F).compDer (KaehlerDifferential.D K F)

private theorem extendDeriv_apply {K R F : Type} [Field K] [CommRing R] [Field F]
    [Algebra K R] [Algebra R F] [Algebra K F] [IsScalarTower K R F] [IsFractionRing R F]
    (D : Derivation K R F) (r : R) : extendDeriv D (algebraMap R F r) = D r := by
  simp [extendDeriv]
  rw [← KaehlerDifferential.map_D K K R F]
  simp [-KaehlerDifferential.map_D]

private theorem algebraic_of_range {K E F : Type} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F] [FinTrdeg K F]
    (he : Algebra.trdeg K E = Algebra.trdeg K F) : Algebra.IsAlgebraic E F := by
  have h₀ := trdeg_lt_aleph0 K F
  have hh := (trdeg_add_eq K E (A := F)).trans he.symm
  have h₁ := (Cardinal.add_lt_aleph0_iff.mp ((hh.trans he).trans_lt h₀)).2
  have ht := congrArg Cardinal.toNat hh
  rw [Cardinal.toNat_add (he.trans_lt h₀) h₁] at ht
  exact trdeg_eq_zero_iff.mp ((Cardinal.toNat_eq_zero.mp
    (show (Algebra.trdeg E F).toNat = 0 by omega)).resolve_right h₁.not_ge)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
theorem direction_nonzero {K : Type} [Field K] [CharZero K]
    (F : Fin 3 → Form K)
    (hi : Function.Injective (MvPolynomial.aeval F : Form K →ₐ[K] Form K))
    (D : Fin 3 → Form K) (hD : D ≠ 0) :
    (fun i => dir D (F i)) ≠ 0 := by
  classical
  intro hzero
  let R := Form K
  let M := FractionRing R
  let δ : Derivation K R R := ∑ i, D i • MvPolynomial.pderiv i
  have hd (p : R) : δ p = dir D p := by
    simp [δ, dir]
    rfl
  let Δ : Derivation K M M :=
    extendDeriv ((Algebra.linearMap R M).compDer δ)
  have hΔ (p : R) : Δ (algebraMap R M p) = algebraMap R M (dir D p) := by
    change extendDeriv _ (algebraMap R M p) = _
    rw [extendDeriv_apply]
    change algebraMap R M (δ p) = _
    rw [hd]
  let g : R →ₐ[K] M := (IsScalarTower.toAlgHom K R M).comp (MvPolynomial.aeval F)
  have hg : Function.Injective g := (IsFractionRing.injective R M).comp hi
  let φ : M →ₐ[K] M := IsFractionRing.liftAlgHom hg
  have hφ (p : R) : φ (algebraMap R M p) = algebraMap R M (MvPolynomial.aeval F p) := by
    exact IsFractionRing.lift_algebraMap hg p
  have hX (i : Fin 3) : Δ (φ (algebraMap R M (MvPolynomial.X i))) = 0 := by
    rw [hφ,MvPolynomial.aeval_X,hΔ]
    have hh := congrFun hzero i
    change dir D (F i) = 0 at hh
    rw [hh,map_zero]
  have hpol (p : R) : Δ (φ (algebraMap R M p)) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap R M (MvPolynomial.C c) = algebraMap K M c := by
        change (algebraMap R M) ((algebraMap K R) c) = _
        exact (IsScalarTower.algebraMap_apply K R M c).symm
      rw [hc,φ.commutes,Δ.map_algebraMap]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,add_zero]
    | mul_X p i hp =>
      rw [map_mul,map_mul,Δ.leibniz,hp,hX,smul_zero,smul_zero,add_zero]
  have hall (a : M) : Δ (φ a) = 0 := by
    obtain ⟨p,q,_,hq⟩ := IsFractionRing.div_surjective R a
    rw [← hq, map_div₀, div_eq_mul_inv, Δ.leibniz, Δ.leibniz_inv, hpol,hpol]
    simp
  let E := φ.fieldRange
  have he : Algebra.trdeg K E = Algebra.trdeg K M := φ.equivFieldRange.trdeg_eq.symm
  have : Algebra.IsAlgebraic E M := algebraic_of_range he
  have : Algebra.IsSeparable E M := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hE (e : E) : Δ (e : M) = 0 := by
    obtain ⟨a,ha⟩ := AlgHom.mem_fieldRange.mp e.property
    rw [← ha]
    exact hall a
  let Δ' : Derivation E M M :=
    { toLinearMap :=
        { toFun := Δ
          map_add' := Δ.map_add
          map_smul' := by
            intro e x
            change Δ ((e : M) * x) = (e : M) * Δ x
            rw [Δ.leibniz,hE,smul_zero,add_zero]
            rfl }
      map_one_eq_zero' := Δ.map_one_eq_zero
      leibniz' := Δ.leibniz }
  have hΔ0 (a : M) : Δ a = 0 := by
    have hh := Δ'.map_aeval (minpoly E a) a
    rw [minpoly.aeval,map_zero] at hh
    have hs : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
    have hn := hs.aeval_derivative_ne_zero (minpoly.aeval E a)
    exact (mul_eq_zero.mp hh.symm).resolve_left hn
  apply hD
  funext i
  have hh := hΔ0 (algebraMap R M (MvPolynomial.X i))
  rw [hΔ,dir_X] at hh
  exact (map_eq_zero_iff _ (IsFractionRing.injective R M)).mp hh

end DML.ProjectivePlane
