module

public import FiniteResiduePoints

/-! A place for a finite-type characteristic-zero domain. After
inverting a chart denominator and 2, any closed point will do. -/
@[expose] public noncomputable section
namespace DML.Reduction
open AlgebraicGeometry CategoryTheory Set Function

theorem fg_over_rat (K : Type) [Field K] [CharZero K] [Algebra.EssFiniteType ℤ K] :
    (⊤ : IntermediateField ℚ K).FG := by
  have : IsScalarTower ℤ ℚ K :=
    IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ℚ) (A := K) (Subsingleton.elim _ _)
  exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_comp ℤ ℚ K)

theorem arithmetic_embedding (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k p),
      2 < p ∧ ∃ i : A →+* WittVector p k, Injective i := by
  let K := FractionRing A
  have := Algebra.EssFiniteType.of_finiteType ℤ A
  have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have fg : (⊤ : IntermediateField ℚ K).FG := by
    refine @fg_over_rat K _ _ ?_
    convert! Algebra.EssFiniteType.comp ℤ A K using 1
    exact Subsingleton.elim _ _
  obtain ⟨f,hf,n,alg,het⟩ := generic_chart (A := A) fg
  let B := Localization.Away (f * 2)
  have : IsDomain B := IsLocalization.Away.isDomain B (mul_ne_zero hf two_ne_zero)
  have hB : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℤ A) (inferInstance : Algebra.FiniteType A B)
  obtain ⟨m,hm,_⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  let x : PrimeSpectrum B := ⟨m,hm.isPrime⟩
  have hx : IsClosed {x} := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hm
  let k := x.asIdeal.ResidueField
  let p := ringChar k
  have hB' : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := by
    convert! hB using 1
    exact Subsingleton.elim _ _
  have hp : p.Prime := @closed_prime B _ hB' x hx
  have : Fact p.Prime := ⟨hp⟩
  have : Finite k := @closed_finite B _ hB' x hx
  have : CharP k p := ringChar.charP _
  let r := (algebraMap B k).comp (algebraMap A B)
  have hu : IsUnit (r (f * 2)) :=
    (IsLocalization.Away.algebraMap_isUnit (f * 2) (S := B)).map (algebraMap B k)
  rw [map_mul,map_ofNat,IsUnit.mul_iff] at hu
  have hgt : 2 < p := hp.two_le.lt_of_ne (by
    intro h
    apply hu.2.ne_zero
    have hzero : (p : k) = 0 := CharP.cast_eq_zero k p
    simpa [← h] using hzero)
  let S := Localization.Away f
  have : IsDomain S := IsLocalization.Away.isDomain S hf
  let b : S →+* k := IsLocalization.Away.lift f hu.1
  obtain ⟨z,hz,_⟩ := witt_embedding k p n b
  exact ⟨p,inferInstance,k,inferInstance,inferInstance,inferInstance,hgt,z.comp (algebraMap A S),
    hz.comp (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hf))⟩

end DML.Reduction
