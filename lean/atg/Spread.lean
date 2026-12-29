module

public import Target
public import OAI.NumberTheory.Vojta.Geometry.Lang.Specialization
public import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Spreading a separated finite-type scheme over a finitely generated
characteristic-zero field to a finite-type integral arithmetic base. -/
@[expose] public section
namespace DML
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

variable {K : Type} [Field K]

theorem fraction_of_overring {R : Type} [CommRing R] [Algebra R K] [IsFractionRing R K]
    (A : Subalgebra R K) : IsFractionRing A K := by
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr
    (fun _ _ h => Subtype.ext h)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,he⟩ := IsFractionRing.div_surjective R z
  exact ⟨algebraMap R A x,algebraMap R A y,he.symm⟩

theorem arithmetic_model [CharZero K] (hK : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ Sp K) [IsSFT π] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra.FiniteType ℤ A)
      (_ : Algebra A K) (_ : IsFractionRing A K)
      (M : Scheme.{0}) (m : M ⟶ Sp A) (_ : IsSFT m) (j : X ⟶ M),
        IsPullback j π m (Sp.map (algebraMap A K)) := by
  classical
  have := IntermediateField.fg_top_iff.mp hK
  have := Algebra.EssFiniteType.of_isLocalization ℚ ℤ⁰
  have := Algebra.EssFiniteType.comp ℤ ℚ K
  obtain ⟨R,hR,hfrac⟩ := Lang.finite_subalg ℤ K
  let T := (RingTower.fg R K).spec
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsFP (show X ⟶ T.obj ⊤ from π) := (⟨⟩ : IsFP π)
  obtain ⟨i,hi,stage⟩ := (Tower.descendsWith_of_spreads (X := T) @IsSeparated
    (f := π) (inferInstance : IsSeparated π)).exists_stage
  lift i to Finset K using hi
  let A := Algebra.adjoin R (i : Set K)
  have hA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans hR (RingTower.finiteType_fg R K i)
  obtain ⟨M,m,j,hfp,pb,hsep⟩ :
      ∃ (M : Scheme.{0}) (m : M ⟶ Sp A) (j : X ⟶ M), IsFP m ∧
        IsPullback j π m (Sp.map (algebraMap A K)) ∧ IsSeparated m := stage
  exact ⟨A,inferInstance,hA,inferInstance,fraction_of_overring A,M,m,⟨⟩,j,pb⟩

end DML
