module

public import LangOrbit
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Every scheme point of a locally finite type K-scheme can be tested
over a finitely generated extension. This includes generic points. -/
@[expose] public section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

namespace DML
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

theorem residue_fg {R : Type} [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (I : Ideal R) [I.IsPrime] :
    (⊤ : IntermediateField K I.ResidueField).FG := by
  have := Algebra.EssFiniteType.of_isLocalization I.ResidueField (R ⧸ I)⁰
  have := Algebra.EssFiniteType.comp R (R ⧸ I) I.ResidueField
  have := Algebra.EssFiniteType.comp K R I.ResidueField
  exact IntermediateField.fg_top _ _

theorem lift_affine {R : Type} [CommRing R] (p : PrimeSpectrum R) :
    ∃ z : Sp p.asIdeal.ResidueField, Sp.map (algebraMap R p.asIdeal.ResidueField) z = p := by
  let z : PrimeSpectrum p.asIdeal.ResidueField := ⟨⊥, inferInstance⟩
  refine ⟨z, PrimeSpectrum.ext ?_⟩
  change Ideal.comap (algebraMap R p.asIdeal.ResidueField) ⊥ = p.asIdeal
  rw [← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

theorem points_of_fg [LocallyOfFiniteType π] (P : X → Prop)
    (h : ∀ (L : Type) [Field L] [Algebra K L], (⊤ : IntermediateField K L).FG →
      ∀ u : Sp L ⟶ X, u ≫ π = Sp.map (algebraMap K L) → ∀ z : Sp L, P (u z))
    (x : X) : P x := by
  obtain ⟨i,p,rfl⟩ := X.affineOpenCover.openCover.exists_eq x
  let R := X.affineOpenCover.X i
  let j : Sp R ⟶ X := X.affineOpenCover.f i
  let _ := (Sp.pre (j ≫ π)).toAlgebra
  have e : Sp.map (algebraMap K R) = j ≫ π := Sp.map_pre _
  have hj : IsOpenImmersion j := X.affineOpenCover.map_prop i
  have : LocallyOfFiniteType (Sp.map (algebraMap K R)) := by
    rw [e]
    exact locallyOfFiniteType_comp j π
  have : Algebra.FiniteType K R := RingHom.finiteType_algebraMap.mp <|
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap K R))).mp this
  let q : PrimeSpectrum R := p
  obtain ⟨z,hz⟩ := lift_affine q
  have heq : (Sp.map (algebraMap R q.asIdeal.ResidueField) ≫ j) ≫ π =
      Sp.map (algebraMap K q.asIdeal.ResidueField) := by
    rw [Category.assoc,← e,← Sp.map_comp,← IsScalarTower.algebraMap_eq]
  have hh := h _ (residue_fg (K := K) q.asIdeal) _ heq z
  rw [Scheme.Hom.comp_apply,hz] at hh
  exact hh

theorem general_type_scheme_of_inputs (exc : ExceptionalLocusTheorem)
    (fin : IntegralFinitenessTheorem) [CharZero K]
    (hK : (⊤ : IntermediateField ℚ K).FG) [GeometricallyIntegral π] [IsProjective π]
    (hg : GeomLogGeneral π ∅) (hdim : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) (hf : f ≫ π = π) : SchemeDML f := by
  have := IsProjective.isProper π
  intro x Y hY
  apply points_of_fg (π := π) (fun y => Visits f y Y) _ x
  intro L _ _ hL u hu z
  exact general_type_of_inputs exc fin hK hL hg hdim f hf u hu z hY

end DML
