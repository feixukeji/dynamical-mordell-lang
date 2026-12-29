module

public import CriticalSpread
public import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A birational map into a normal integral target is smooth wherever
it is quasi-finite. Use the relative normalization in Zariski's main
theorem, with the section calculation on affine opens. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Vojta.Geometry

theorem integral_surjective {A B K : Type} [CommRing A] [CommRing B] [Field K]
    [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]
    (f : A →+* B) (hf : f.IsIntegral) (i : B →+* K) (hi : Injective i)
    (he : ∀ a, i (f a) = algebraMap A K a) : Function.Surjective f := by
  let _ := f.toAlgebra
  let j : B →ₐ[A] K := ⟨i,he⟩
  intro b
  have h : _root_.IsIntegral A (j b) := IsIntegral.map j
    (show _root_.IsIntegral A b from hf b)
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  exact ⟨a,hi ((he a).trans ha)⟩

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

/-- Adapted from OpenAI Math (Apache 2.0), SiegelZeros/Structure/
DominantFunctionFieldHom, IsAffineOpen.isIntegrallyClosed_of_stalks.
Here normality is the explicit stalk hypothesis on a DML candidate. -/
theorem affine_normal (hn : ∀ x : Y, IsIntegrallyClosed (Y.Os x))
    {U : Y.Opens} (hU : IsAffineOpen U) [Nonempty U] : IsIntegrallyClosed Γ(Y,U) := by
  let (p : PrimeSpectrum Γ(Y,U)) : Algebra Γ(Y,U) (Y.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨hU.fromSpec p,(hU.isoSpec.inv p).2⟩
  have (p : Ideal Γ(Y,U)) [hp : p.IsPrime] :
      IsLocalization.AtPrime (Y.presheaf.stalk (hU.fromSpec ⟨p,hp⟩)) p :=
    hU.isLocalization_stalk' ⟨p,hp⟩ (hU.isoSpec.inv _).2
  exact IsIntegrallyClosed.of_isLocalization_maximal
    (fun p hp => Y.presheaf.stalk (hU.fromSpec ⟨p,hp.isPrime⟩)) (fun _ _ => hn _)

theorem integral_birat_iso (hn : ∀ x : Y, IsIntegrallyClosed (Y.Os x))
    (f : X ⟶ Y) [IsIntegralHom f] (hb : Birat f) : IsIso f := by
  have := hb.isDominant
  have : IsClosedImmersion f := by
    apply isClosedImmersion_iff_isAffineHom.mpr
    refine ⟨inferInstance,fun U hU => ?_⟩
    by_cases hu : Nonempty U
    · obtain ⟨x,hx⟩ := f.denseRange.exists_mem_open U.isOpen (Set.nonempty_coe_sort.mp hu)
      have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x,hx⟩⟩
      have := affine_normal hn hU
      have := functionField_isFractionRing_of_isAffineOpen Y U hU
      let e := RingEquiv.ofBijective f.mapFn hb.bijective_mapFn
      let i : Γ(X,f ⁻¹ᵁ U) →+* Y.functionField :=
        e.symm.toRingHom.comp (X.germToFunctionField (f ⁻¹ᵁ U)).hom
      have hi : Injective i := e.symm.injective.comp (X.germToFunctionField_injective _)
      apply integral_surjective (f.app U).hom (f.isIntegral_app U hU) i hi
      intro a
      apply e.symm_apply_eq.mpr
      change (X.germToFunctionField (f ⁻¹ᵁ U)) (f.app U a) = f.mapFn (Y.germToFunctionField U a)
      rw [← X.algebraMap_germ_eq_germToFunctionField (x := x) (show x ∈ f ⁻¹ᵁ U from hx),
        ← Y.algebraMap_germ_eq_germToFunctionField hx,← f.germ_stalkMap_apply U x hx]
      exact (f.mapFn_toFn x _).symm
    · have he : U = ⊥ := SetLike.ext fun x => iff_of_false (fun h => hu ⟨⟨x,h⟩⟩) (fun h => h)
      subst U
      have : Subsingleton Γ(X,f ⁻¹ᵁ ⊥) := by rw [Scheme.Hom.preimage_bot]; infer_instance
      exact Function.surjective_to_subsingleton _
  have : AlgebraicGeometry.Surjective f :=
    ⟨range_eq_univ.mp (f.isClosedMap.isClosed_range.closure_eq.symm.trans f.denseRange.closure_range)⟩
  exact isIso_of_isClosedImmersion_of_surjective f

theorem birat_quasi_open (hn : ∀ x : Y, IsIntegrallyClosed (Y.Os x))
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (hb : Birat f) : IsOpenImmersion (f.quasiFiniteLocus.ι ≫ f) := by
  have hbir : Birat f.fromNormalization := by
    obtain ⟨U,i,_,_,_,_⟩ := hb
    exact Birat.of_dominant_section (f := f.fromNormalization) (i := i ≫ f.toNormalization)
      (j := i ≫ f) (by rw [Category.assoc,f.toNormalization_fromNormalization])
  have := integral_birat_iso hn _ hbir
  let V := f.quasiFiniteLocus
  change IsOpenImmersion (V.ι ≫ f)
  rw [← f.toNormalization_fromNormalization,← Category.assoc]
  exact inferInstanceAs (IsOpenImmersion
    ((f.quasiFiniteLocus.ι ≫ f.toNormalization) ≫ f.fromNormalization))

theorem birat_smooth_of_quasiFinite (hn : ∀ x : Y, IsIntegrallyClosed (Y.Os x))
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (hb : Birat f) (x : X) (hx : f.QuasiFiniteAt x) : f.SmoothAt x := by
  let V := f.quasiFiniteLocus
  have ho : IsOpenImmersion (V.ι ≫ f) := birat_quasi_open hn f hb
  exact Scheme.Hom.SmoothAt.of_open ((V.ι ≫ f).smoothAt (⟨x,hx⟩ : V.toScheme))

theorem qp_birat_smooth {K : Type} [Field K] (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) (x : X)
    (hx : f.QuasiFiniteAt x) : f.SmoothAt x := by
  have := qp_noetherian π
  have := IsQuasiProjective.isSeparated π
  have := IsQuasiProjective.locallyOfFiniteType π
  have : IsSeparated (f ≫ π) := by rw [hf]; infer_instance
  have := IsSeparated.of_comp f π
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation f := Scheme.Hom.fp_iff_forall_fpAt.mpr fun z =>
    Scheme.Hom.FPAt.of_comp (g := π) (by rw [hf]; exact π.fpAt _) (π.fpAt _)
  exact birat_smooth_of_quasiFinite hn f hb x hx

end DML
