module

public import MonomialValues
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Rational coordinates for a valuation of a surface function field.
Rational independence is expressed as injectivity on exponent pairs. -/
@[expose] public noncomputable section
namespace DML.Eigen
open MvPolynomial Function Set

variable {K F : Type} [Field K] [Field F] [Algebra K F]

abbrev Poly (K : Type) [Field K] := MvPolynomial (Fin 2) K

def TrivialOn (K : Type) [Field K] [Algebra K F] (v : AddValuation F (WithTop ℝ)) : Prop :=
  ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 0

structure Realizes (K : Type) [Field K] [Algebra K F] (z : Fin 2 → F) (w : ℝ × ℝ)
    (v : AddValuation F (WithTop ℝ)) : Prop where
  trivial : TrivialOn K v
  first : v (z 0) = ↑w.1
  second : v (z 1) = ↑w.2
  indep : Function.Injective (wt w)

structure Chart (K : Type) [Field K] (F : Type) [Field F] [Algebra K F] where
  z : Fin 2 → F
  inj : Function.Injective (aeval z : Poly K →ₐ[K] F)
  gen : ∀ r : F, ∃ P Q : Poly K, r = aeval z P / aeval z Q

variable {z : Fin 2 → F} {w : ℝ × ℝ} {v : AddValuation F (WithTop ℝ)}

theorem Realizes.injective (h : Realizes K z w v) :
    Function.Injective (aeval z : Poly K →ₐ[K] F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P he
  by_contra hp
  have ht := monomial_values v h.trivial z w h.first h.second h.indep P hp
  rw [he,v.map_zero] at ht
  exact WithTop.coe_ne_top ht.symm

namespace Chart

variable (C : Chart K F)

theorem substitution (h : Realizes K z w v) :
    ∃ ψ : F →ₐ[K] F, ∀ i, ψ (C.z i) = z i := by
  let j := (aeval C.z : Poly K →ₐ[K] F).toRingHom
  let _ := j.toAlgebra
  have : FaithfulSMul (Poly K) F := (faithfulSMul_iff_algebraMap_injective _ _).mpr C.inj
  have : IsFractionRing (Poly K) F := IsFractionRing.of_field _ _ C.gen
  let φ : F →+* F := IsFractionRing.lift (g := (aeval z : Poly K →ₐ[K] F).toRingHom) h.injective
  have he (P : Poly K) : φ (aeval C.z P) = aeval z P :=
    IsFractionRing.lift_algebraMap (g := (aeval z : Poly K →ₐ[K] F).toRingHom) h.injective P
  refine ⟨⟨φ,fun c => ?_⟩,fun i => ?_⟩
  · change φ (algebraMap K F c) = algebraMap K F c
    simpa only [aeval_C] using he (MvPolynomial.C c)
  · change φ (C.z i) = z i
    simpa only [aeval_X] using he (X i)

theorem realize (h : Realizes K z w v) :
    ∃ V : AddValuation F (WithTop ℝ), Realizes K C.z w V := by
  obtain ⟨ψ,hψ⟩ := C.substitution h
  refine ⟨v.comap ψ.toRingHom,⟨fun c hc => ?_,?_,?_ ,h.indep⟩⟩
  · change v (ψ (algebraMap K F c)) = 0
    rw [ψ.commutes,h.trivial c hc]
  · change v (ψ (C.z 0)) = _
    rw [hψ,h.first]
  · change v (ψ (C.z 1)) = _
    rw [hψ,h.second]

end Chart

end DML.Eigen
