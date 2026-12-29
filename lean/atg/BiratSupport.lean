module

public import GeometricFinite

/-! Birationality on a periodic component and on the normalization.
A dense open in a noetherian scheme meets each irreducible component.
The component can be reduced even when the ambient scheme is not. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}}

theorem meets_component [AlgebraicGeometry.IsNoetherian X]
    {S : Set X} (hs : S ∈ irreducibleComponents X)
    {D : Set X} (hd : Dense D) : (D ∩ S).Nonempty := by
  let z := hs.1.genericPoint
  have hz : IsGenericPoint z S := hs.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ hs)
  let T := {U ∈ irreducibleComponents X | z ∉ U}
  have hT : T.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  have hc : IsClosed (⋃ U ∈ T, U) :=
    hT.isClosed_biUnion fun U h => isClosed_of_mem_irreducibleComponents _ h.1
  have hne : (⋃ U ∈ T, U)ᶜ.Nonempty :=
    ⟨z,fun h => by obtain ⟨U,hU,hu⟩ := mem_iUnion₂.mp h; exact hU.2 hu⟩
  obtain ⟨x,hx,hdx⟩ := hd.inter_open_nonempty _ hc.isOpen_compl hne
  obtain ⟨U,hU,hxu⟩ := (show x ∈ ⋃₀ irreducibleComponents X by
    rw [sUnion_irreducibleComponents]; trivial)
  have hzu : z ∈ U := by
    by_contra hn
    exact hx (mem_iUnion₂.mpr ⟨U,⟨hU,hn⟩,hxu⟩)
  have hsub : S ⊆ U := fun _ h => (hz.specializes h).mem_closed
    (isClosed_of_mem_irreducibleComponents _ hU) hzu
  exact ⟨x,hdx,hs.2 hU.1 hsub hxu⟩

theorem birat_component [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsIntegral Y]
    (j : Y ⟶ X) [IsClosedImmersion j] (hs : range j ∈ irreducibleComponents X)
    (f : X ⟶ X) (hb : Birat f) (g : Y ⟶ Y) [IsDominant g]
    (he : g ≫ j = j ≫ f) : Birat g := by
  have : AlgebraicGeometry.IsNoetherian Y :=
    { LocallyOfFiniteType.isLocallyNoetherian j, QuasiCompact.compactSpace_of_compactSpace j with }
  obtain ⟨U,i,_,_,_,_⟩ := hb
  let p := pullback.fst j i
  let q := pullback.snd j i
  have hp : IsPullback p q j i := .of_hasPullback ..
  obtain ⟨_,hx,y,rfl⟩ := meets_component hs i.denseRange
  have : IsDominant p := ⟨p.isOpenMap.isOpen_range.dense
    ⟨y,by rw [range_fst_of_isPullback hp]; exact hx⟩⟩
  have : IsImmersion ((p ≫ g) ≫ j) := by
    rw [Category.assoc,he,← Category.assoc,hp.w,Category.assoc]
    infer_instance
  have := IsImmersion.of_comp (p ≫ g) j
  have : QuasiCompact p := quasiCompact_of_compactSpace p
  have := isOpenImmersion_of_isDominant (p ≫ g)
  exact ⟨_,p,inferInstance,inferInstance,inferInstance,inferInstance⟩

theorem birat_of_finite_section [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (j : Y ⟶ X) [IsFinite j] (hj : Function.Surjective j)
    (U : X.Opens) (hu : (U : Set X).Nonempty) (b : U.toScheme ⟶ Y)
    (he : b ≫ j = U.ι) : Birat j := by
  have := Opens.isDominant_ι (U.isOpen.dense hu)
  have : IsDominant j := ⟨hj.denseRange⟩
  obtain ⟨x,hx⟩ := hu
  let y : U.toScheme := ⟨genericPoint X,(genericPoint_specializes x).mem_open U.isOpen hx⟩
  have hy : j (genericPoint Y) = j (b y) := by
    have h := (genericPoint_spec Y).image j.continuous
    rw [image_univ,j.denseRange.closure_range] at h
    rw [← Scheme.Hom.comp_apply,he]
    exact h.eq (genericPoint_spec X)
  have : IsDominant b := by
    rw [isDominant_iff,denseRange_iff_closure_range]
    apply eq_univ_of_univ_subset
    rw [← genericPoint_closure Y]
    exact closure_mono (singleton_subset_iff.mpr
      ⟨y,(IntegralFibers.incomparable j (genericPoint_specializes _) hy).symm⟩)
  exact Birat.of_dominant_section he

end DML
