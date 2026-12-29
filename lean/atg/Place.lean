module

public import GoodCycle
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Unramified.LocalStructure
public import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift

/-! The arithmetic base admits an étale coordinate chart over ℤ on a
principal open containing the generic point. Closed points have finite
residue fields, including when the base has positive relative dimension. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set Filter

theorem closed_finite {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    (x : PrimeSpectrum A) (hx : IsClosed {x}) : Finite x.asIdeal.ResidueField := by
  have := jacobson_int
  have : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hx
  let L := x.asIdeal.ResidueField
  have : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℤ A) (inferInstance : Algebra.FiniteType A L)
  have hfin : Module.Finite ℤ L := by
    convert! finite_of_finite_type_of_isJacobsonRing ℤ L using 1
    exact Subsingleton.elim _ _
  let p := ringChar L
  have : Fact p.Prime := ⟨closed_prime x hx⟩
  let _ := ZMod.algebra L p
  have hfp : Module.Finite (ZMod p) L := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) L (hM := hfin)
  exact Module.finite_of_finite (ZMod p)

theorem generic_chart {A K : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    (fg : (⊤ : IntermediateField ℚ K).FG) :
    ∃ f : A, f ≠ 0 ∧ ∃ (n : ℕ) (_ : Algebra (MvPolynomial (Fin n) ℤ) (Localization.Away f)),
      Algebra.IsStandardEtale (MvPolynomial (Fin n) ℤ) (Localization.Away f) := by
  have := Function.Injective.isDomain _ (IsFractionRing.injective A K)
  have : Algebra.FinitePresentation ℤ A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  have := IntermediateField.fg_top_iff.mp fg
  have : Algebra.FormallySmooth ℤ K := .comp _ ℚ _
  have : IsLocalization (⊥ : Ideal A).primeCompl K := by
    rw [show (⊥ : Ideal A).primeCompl = nonZeroDivisors A by ext; simp [mem_nonZeroDivisors_iff_ne_zero]]
    infer_instance
  have : Algebra.IsSmoothAt ℤ (⊥ : Ideal A) :=
    Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv (⊥ : Ideal A).primeCompl K (Localization.AtPrime (⊥ : Ideal A))).restrictScalars ℤ)
  obtain ⟨f,hf,n,a,_,h⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := ℤ) (p := (⊥ : Ideal A))
  exact ⟨f,hf,n,a,h⟩

end DML
