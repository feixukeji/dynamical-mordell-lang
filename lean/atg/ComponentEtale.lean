module

public import SplittingSlope
public import BiratSupport

/-! Normalizing a component of a fibre product introduces no
ramification over the open where the common projection is étale. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function Set TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Vojta.Geometry

variable {T V W D B : Scheme.{0}} {K : Type} [Field K]

theorem factor_locus [AlgebraicGeometry.IsReduced V] (i : V ⟶ T) (t : T)
    (h : range i ⊆ closure {t}) :
    ∃ j : V ⟶ locus t, j ≫ incl t = i := by
  let Z := Closeds.closure ({t} : Set T)
  have he : vanishingIdeal Z ≤ i.ker := by
    rw [← Scheme.IdealSheafData.map_bot,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,
      map_vanishingIdeal]
    apply vanishingIdeal_antimono
    apply Closeds.closure_le.mpr
    exact (image_subset_range _ _).trans h
  have h' : (incl t).ker ≤ i.ker := by
    change (vanishingIdeal Z).subschemeι.ker ≤ _
    rwa [ker_subschemeι]
  exact ⟨_,IsClosedImmersion.lift_fac _ _ h'⟩

theorem etale_chart (π : B ⟶ Sp K) [Smooth π] (g : T ⟶ B) {y : T} (he : g.EtaleAt y) :
    ∃ (A : Scheme.{0}) (j : A ⟶ T), AlgebraicGeometry.IsIntegral A ∧
      IsOpenImmersion j ∧ Etale (j ≫ g) ∧ y ∈ range j := by
  let U : T.Opens := ⟨{z | g.EtaleAt z},isOpen_iff_mem_nhds.mpr
    fun _ h => Scheme.Hom.EtaleAt.eventually h⟩
  let z : U.toScheme := ⟨y,he⟩
  have : Etale (U.ι ≫ g) := Scheme.Hom.etale_iff_forall_etaleAt.mpr
    fun w => (U.ι.etaleAt w).comp w.property
  let p := (U.ι ≫ g) ≫ π
  have : Smooth p := by unfold p; infer_instance
  let V : U.toScheme.Opens := ⟨_,(p.isClopen_component_of_smooth
    (irreducibleComponent_mem_irreducibleComponents z)).isOpen⟩
  have : IrreducibleSpace V.toScheme :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  refine ⟨_,V.ι ≫ U.ι,(V.ι ≫ p).isIntegral_of_smooth,inferInstance,?_,
    ⟨⟨z,mem_irreducibleComponent⟩,rfl⟩⟩
  rw [Category.assoc]
  infer_instance

theorem component_chart [AlgebraicGeometry.IsNoetherian T]
    [AlgebraicGeometry.IsIntegral V] (j : V ⟶ T) [IsOpenImmersion j]
    (t : T) (ht : IsMax t) (hj : t ∈ range j) :
    ∃ v : V ⟶ locus t, IsOpenImmersion v ∧ v ≫ incl t = j := by
  obtain ⟨x,hx⟩ := hj
  have hs : j (genericPoint V) ⤳ t := hx ▸ (genericPoint_specializes x).map j.continuous
  have eq : j (genericPoint V) = t := (hs.antisymm (ht hs)).eq
  have sub : range j ⊆ closure {t} := by
    rintro _ ⟨y,rfl⟩
    rw [← eq,← specializes_iff_mem_closure]
    exact (genericPoint_specializes y).map j.continuous
  obtain ⟨v,hv⟩ := factor_locus j t sub
  have : IsImmersion (v ≫ incl t) := by rw [hv]; infer_instance
  have := IsImmersion.of_comp v (incl t)
  have : IsDominant v := by
    have hh : v (genericPoint V) = genericPoint (locus t) := by
      apply (incl t).isEmbedding.injective
      rw [← Scheme.Hom.comp_apply,hv,eq,locus_generic]
    exact ⟨fun a => (genericPoint_specializes a).mem_closed isClosed_closure
      (subset_closure ⟨_,hh⟩)⟩
  have : AlgebraicGeometry.IsNoetherian (locus t) :=
    { LocallyOfFiniteType.isLocallyNoetherian (incl t),
      QuasiCompact.compactSpace_of_compactSpace (incl t) with }
  have := QuasiCompact.compactSpace_of_compactSpace j
  have := quasiCompact_of_compactSpace v
  exact ⟨v,isOpenImmersion_of_isDominant v,hv⟩

theorem etale_normalized [AlgebraicGeometry.IsNoetherian T]
    [AlgebraicGeometry.IsIntegral D] (π : B ⟶ Sp K) [Smooth π]
    (g : T ⟶ B) {t : T} (ht : IsMax t)
    (p : D ⟶ locus t) [IsFinite p] (hb : Birat p)
    (d : D) (he : g.EtaleAt (incl t (p d))) :
    (p ≫ incl t ≫ g).EtaleAt d := by
  obtain ⟨A,j,_,_,hj,z,hz⟩ := etale_chart π g he
  have hs : t ⤳ incl t (p d) := specializes_iff_mem_closure.mpr
    ((locus_range t).le (mem_range_self _))
  obtain ⟨v,_,hv⟩ := component_chart j t ht
    (hs.mem_open j.isOpenEmbedding.isOpen_range ⟨z,hz⟩)
  have e : p d = v z := (incl t).isEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply v,hv,hz])
  have sq := IsPullback.of_hasPullback p v
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback sq d z e
  have : Nonempty (pullback p v : Scheme.{0}) := ⟨w⟩
  have := isIntegral_of_isOpenImmersion (pullback.fst p v)
  have := integral_birat_iso (normal_of_smooth ((j ≫ g) ≫ π)) _ (hb.baseChange sq)
  rw [← hw]
  apply Scheme.Hom.EtaleAt.of_open
  rw [← Category.assoc,pullback.condition,Category.assoc,← Category.assoc v,hv]
  exact Scheme.Hom.etaleAt _ _

end DML.Ramification
