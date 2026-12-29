module

public import SurfaceCollision
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! Pass from an arbitrary arithmetic open to a principal open with the
same fraction field. Transfer collisions back to the original model. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

/-- The Jacobson criterion in dimension one. The integer-unit argument
is also used in OpenAI Math, Modularity/LLC/ModelRigid, jacobson_Int.
We only need the criterion for arithmetic bases, not the moduli theory. -/
theorem jacobson_int : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases h : I ≠ ⊥
  · have := hI.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal
  · rw [not_not.mp h]
    exact le_bot_iff.mp (fun x hx => by
      have hunit := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 4)
      change x = 0
      omega)

variable {A K : Type} [CommRing A] [Field K] [Algebra.FiniteType ℤ A]
    [Algebra A K] [IsFractionRing A K]

theorem arithmetic_away (U : (Sp A).Opens) (z : Sp K) (d : A)
    (hd : Sp.map (algebraMap A K) z ∈ PrimeSpectrum.basicOpen d)
    (hsub : (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum A)) ⊆ (U : Set (Sp A)))
    (R : Type) [CommRing R] [Algebra A R] [IsLocalization.Away d R] [Algebra.FiniteType A R] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R)
      (_ : Algebra R K) (_ : IsFractionRing R K) (b : Sp R ⟶ Sp A),
      IsOpenImmersion b ∧ Sp.map (algebraMap R K) ≫ b = Sp.map (algebraMap A K) ∧
      range b ⊆ U := by
  have := Function.Injective.isDomain _ (IsFractionRing.injective A K)
  have hunit : IsUnit (algebraMap A K d) := by
    apply isUnit_iff_ne_zero.mpr
    exact fun h => hd (show algebraMap A K d ∈ (show PrimeSpectrum K from z).asIdeal from
      h.symm ▸ Ideal.zero_mem _)
  let φ : R →+* K := IsLocalization.Away.lift d hunit
  let _ := φ.toAlgebra
  have hsc : IsScalarTower A R K :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => (IsLocalization.Away.lift_eq d hunit x).symm)
  have ht : Algebra.FiniteType ℤ R := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℤ A) (inferInstance : Algebra.FiniteType A R)
  have hf := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers d) R K
  refine ⟨R,inferInstance,ht,inferInstance,hf,Sp.map (algebraMap A R),
    IsOpenImmersion.of_isLocalization d,?_,?_⟩
  · rw [← Sp.map_comp,← IsScalarTower.algebraMap_eq]
  · exact (PrimeSpectrum.localization_away_comap_range R d).le.trans hsub

theorem principal_arithmetic_open (U : (Sp A).Opens)
    (z : Sp K) (hu : Sp.map (algebraMap A K) z ∈ U) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R)
      (_ : Algebra R K) (_ : IsFractionRing R K) (b : Sp R ⟶ Sp A),
      IsOpenImmersion b ∧ Sp.map (algebraMap R K) ≫ b = Sp.map (algebraMap A K) ∧
      range b ⊆ U := by
  obtain ⟨_,⟨d,rfl⟩,hd,hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).exists_subset_of_mem_open hu U.isOpen
  exact arithmetic_away U z d hd hsub (Localization.Away d)

theorem shrink_arithmetic_open {V : (Sp A).Opens} (e : Sp K ⟶ V.toScheme)
    (he : e ≫ V.ι = Sp.map (algebraMap A K)) (z : Sp K)
    (B : V.toScheme.Opens) (hB : e z ∈ B) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R)
      (_ : Algebra R K) (_ : IsFractionRing R K) (b : Sp R ⟶ V.toScheme),
      IsOpenImmersion b ∧ Sp.map (algebraMap R K) ≫ b = e ∧
      range b ⊆ B ∧ ∀ y ∈ closedPoints (Sp R), b y ∈ closedPoints V.toScheme := by
  let U := V.ι ''ᵁ B
  have hu : Sp.map (algebraMap A K) z ∈ U := by
    rw [← he,Scheme.Hom.comp_apply]
    exact ⟨e z,hB,rfl⟩
  obtain ⟨R,inst,ht,ha,hf,g,hg,hg',hr⟩ := principal_arithmetic_open U z hu
  have hsub : range g ⊆ range V.ι := hr.trans (image_subset_range _ _)
  let b := IsOpenImmersion.lift V.ι g hsub
  have hb : b ≫ V.ι = g := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion (b ≫ V.ι) := hb.symm ▸ hg
  have ho := IsOpenImmersion.of_comp b V.ι
  refine ⟨R,inst,ht,ha,hf,b,ho,?_,?_,?_⟩
  · rw [← cancel_mono V.ι,Category.assoc,hb,hg',he]
  · rintro _ ⟨w,rfl⟩
    obtain ⟨v,hv,eq⟩ := hr (mem_range_self w)
    have ee : V.ι (b w) = g w := by rw [← Scheme.Hom.comp_apply,hb]
    exact (V.ι.isEmbedding.injective (eq.trans ee.symm)) ▸ hv
  · have := jacobson_int
    have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ)
    intro y hy
    have hc := g.closePoints_subset_preimage_closedPoints hy
    apply preimage_closedPoints_subset V.ι.isEmbedding.injective V.ι.continuous
    rw [mem_preimage,← Scheme.Hom.comp_apply,hb]
    exact hc

end DML
