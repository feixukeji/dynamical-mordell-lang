module

public import Puncture
public import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting
public import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
public import SpreadOrbit
public import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
public import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-! Extend every rational point of the generic fibre of a proper scheme
over a Dedekind domain to a section. The same model works for all visits. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

variable {A K : Type} [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]

theorem dedekind_stalk (x : Sp A) : ValuationRing ((Sp A).presheaf.stalk x) := by
  let p : PrimeSpectrum A := x
  let R := Localization.AtPrime p.asIdeal
  have : IsPrincipalIdealRing R := IsDedekindDomain.isPrincipalIdealRing R
  have : ValuationRing R := inferInstance
  let e : ((Sp A).presheaf.stalk x) ≃+* R :=
    (Spec.stalkIso (.of A) p).commRingCatIsoToRingEquiv
  have : PreValuationRing ((Sp A).presheaf.stalk x) := by
    constructor
    intro a b
    obtain ⟨c,h⟩ := ValuationRing.cond (e a) (e b)
    refine ⟨e.symm c,?_⟩
    rcases h with h|h
    · exact Or.inl (e.injective (by rw [map_mul,e.apply_symm_apply,h]))
    · exact Or.inr (e.injective (by rw [map_mul,e.apply_symm_apply,h]))
  exact ⟨⟩

theorem extend_proper_point {V : Scheme.{0}} (q : V ⟶ Sp A) [IsProper q]
    (u : Sp K ⟶ V) (hu : u ≫ q = Sp.map (algebraMap A K)) :
    ∃ s : sectionsOf q, Sp.map (algebraMap A K) ≫ s.val = u := by
  let η := Sp.map (algebraMap A K)
  have : IsDominant η := dominant_Sp _ (IsFractionRing.injective A K)
  have : IsPreimmersion η := IsPreimmersion.of_isLocalization A⁰
  have hi := IsGenericInclusion.of_isDominant η
  have : QuasiCompact u := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have := isIntegral_image u
  let p := u.imageι ≫ q
  have : IsProper p := inferInstanceAs (IsProper (u.imageι ≫ q))
  have : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have he : u.toImage ≫ p = η := by
    unfold p
    rw [← Category.assoc,u.toImage_imageι]
    exact hu
  have pb : IsPullback η (𝟙 _) (𝟙 _) η := .of_id_snd
  obtain ⟨U,_,_,r,b,hr,hrb,hb⟩ := Lang.spreadHom hi pb p (𝟙 _) u.toImage
    (by rw [he,Category.comp_id]) (U₀ := ⊤) trivial
  have hdom : IsDominant (r ≫ b) := by rw [hrb]; infer_instance
  have := IsDominant.of_comp r b
  have hout : IsDominant (r ≫ (𝟙 (Sp A) ⁻¹ᵁ U).ι) := by rw [hr]; infer_instance
  have := IsDominant.of_comp r (𝟙 (Sp A) ⁻¹ᵁ U).ι
  have bir : Birat p := Birat.of_dominant_section (hb.trans (Category.comp_id _))
  have hp : IsIso p := isIso_of_range_subset_isoLocus .of_id_fst (by
    intro x _
    have := dedekind_stalk x
    exact bir.mem_isoLocus_of_valuationRing x)
  refine ⟨⟨inv p ≫ u.imageι, ?_⟩, ?_⟩
  · rw [Category.assoc]
    exact IsIso.inv_hom_id p
  · change η ≫ inv p ≫ u.imageι = u
    rw [← he,Category.assoc,IsIso.hom_inv_id_assoc,u.toImage_imageι]

open NumberField OAI.NumberTheory.Transcendence.Arith Filter

theorem integers_dedekind (F : Type) [Field F] [NumberField F] :
    IsDedekindDomain (countingBase (∅ : Finset (FinPlace F))) := by
  have he : countingBase (∅ : Finset (FinPlace F)) = ⊥ :=
    by simp only [countingBase,Finset.coe_empty,IsDedekindDomain.integer_empty]
  rw [he]
  have : IsLocalization (⊥ : Submonoid (𝓞 F)) (𝓞 F) := IsLocalization.self bot_le
  have := IsLocalization.isLocalization_of_algEquiv (⊥ : Submonoid (𝓞 F))
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 F) F)).symm
  exact IsLocalization.isDedekindDomain (𝓞 F) (M := ⊥) bot_le _

/-- Over a number field, the proper model and integral sections in the
collision theorem can be constructed, for every layer of a candidate.
The assertion concerns reduction on the smooth projective curve model. -/
theorem ArithmeticCandidate.number_field_collisions (t : ArithmeticCandidate)
    [NumberField t.K] (l : ℕ) :
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp t.K) (down : Y → t.r.c.X)
      (M : ReductionModel ρ), M.S = ∅ ∧ IsProjective ρ ∧ GeometricallyIntegral ρ ∧
      SmoothOfRelativeDimension 1 ρ ∧ ¬ GeomLogGeneral ρ ∅ ∧
      ∃ (τ : ℕ → ℕ) (s : ℕ → sectionsOf ρ) (N : ℕ) (a : ℕ → sectionsOf M.model),
        StrictMono τ ∧ Function.Injective (fun n => (s n).val t.r.z) ∧
        (∀ n, down ((s n).val t.r.z) = (⇑t.r.c.f)^[τ n] t.r.c.x ∧
          (⇑t.r.c.f)^[τ n] t.r.c.x ∈ (t.r.c.chain.layer l).carrier) ∧
        (∀ n, Sp.map (algebraMap (countingBase M.S) t.K) ≫ (a n).val = (s n).val ≫ M.j) ∧
        ∀ᶠ n in atTop, ∃ y ∈ closedPoints (Sp (countingBase M.S)),
          ∃ j < N, j < n ∧ (a j).val y = (a n).val y := by
  obtain ⟨Y,ρ,down,hp,hgeo,hs,hng,τ,s,N,ht,hinj,hit,col⟩ := t.marked_collisions l
  have := GeometricallyIntegral.isIntegral_of_subsingleton ρ
  have := IsProjective.isProper ρ
  obtain ⟨M,hempty⟩ := countSpec.model ρ ∅
  have : IsDedekindDomain (countingBase M.S) := by rw [hempty]; exact integers_dedekind _
  have := countingBase_finiteType M.S
  let η := Sp.map (algebraMap (countingBase M.S) t.K)
  have eq (n : ℕ) : ((s n).val ≫ M.j) ≫ M.model = η := by
    rw [Category.assoc,M.pb.w,← Category.assoc,(s n).property,Category.id_comp]
    rfl
  choose a ha using fun n => extend_proper_point M.model _ (eq n)
  refine ⟨Y,ρ,down,M,hempty,hp,hgeo,hs,hng,τ,s,N,a,ht,hinj,hit,ha,?_⟩
  apply col (countingBase M.S) M.Y M.model M.j M.pb a
  intro n
  rw [← Scheme.Hom.comp_apply,ha,Scheme.Hom.comp_apply]

end DML
