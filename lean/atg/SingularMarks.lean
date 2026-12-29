module

public import Puncture
public import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionTransport
public import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! Use the singular projective closure of the visited curve itself for
integral sections. Resolution is only needed to check log general type. -/
@[expose] public section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.MixedTate

variable {K : Type} [Field K] [CharZero K] {X Y : Scheme.{0}}

theorem dim_open [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : Y ⟶ Sp K) [LocallyOfFiniteType π] (j : X ⟶ Y)
    [IsOpenImmersion j] [IsDominant j] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨x,hx⟩ := j.denseRange.exists_mem_open π.smoothLocus.isOpen
    π.dense_smoothLocus_of_perfectField.nonempty
  have hs : π.SmoothAt (j x) := ⟨π.fpAt _,Scheme.Hom.mem_smoothLocus.mp hx⟩
  rw [← hs.rdim_eq_of_irreducible,← ((j.smoothAt x).comp hs).rdim_eq_of_irreducible,
    (j.smoothAt x).rdim_comp hs,j.rdim_of_etale,zero_add]

theorem projective_closure (π : X ⟶ Sp K) [IsQuasiProjective π] [GeometricallyIntegral π] :
    ∃ (Y : Scheme.{0}) (ρ : Y ⟶ Sp K) (j : X ⟶ Y),
      IsProjective ρ ∧ GeometricallyIntegral ρ ∧ IsOpenImmersion j ∧
      IsDominant j ∧ j ≫ ρ = π ∧ topologicalKrullDim Y = topologicalKrullDim X := by
  obtain ⟨ι,_,g,hg⟩ := IsQuasiProjective.embedding (f := π)
  let a := prod.lift π g
  let j := a.toImage
  let r : Sp K ⨯ PSpace ι ⟶ Sp K := prod.fst
  let ρ := a.imageι ≫ r
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := qp_noetherian π
  have : IsImmersion a := hg
  have := isIntegral_image a
  have := IsProjective.of_isClosedImmersion a.imageι
  have : IsProjective ρ := inferInstanceAs (IsProjective (a.imageι ≫ prod.fst))
  have := IsProjective.isProper ρ
  have e : j ≫ ρ = π := by
    unfold j ρ r
    rw [Scheme.Hom.toImage_imageι_assoc]
    exact prod.lift_fst ..
  have hgeo : GeometricallyIntegral ρ := by
    apply geom_integral_of_dominant _ j
    rw [e]
    infer_instance
  exact ⟨_,ρ,j,inferInstance,hgeo,inferInstance,inferInstance,e,(dim_open ρ j).symm⟩

theorem singular_marks (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    (hd : topologicalKrullDim X = 1) :
    ∃ N : ℕ, ∀ D : Set X, IsClosed D → D ≠ univ →
      N ≤ D.ncard → GeomLogGeneral π D := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := IsProjective.isProper π
  obtain ⟨Y,f,hf⟩ := exists_resolves π isClosed_empty (Set.empty_ne_univ (α := X))
  have := hf.integral
  have := hf.projective
  have := hf.proper_comp
  have := hf.geomIntegral
  have := hf.proper
  have := hf.birat.surjective
  have sm := hf.snc.smooth
  have hd' : topologicalKrullDim Y = 1 := by
    obtain ⟨U,j,ho,hdom,ho',hdm'⟩ := hf.birat
    have : Nonempty U := j.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion j
    exact (dim_open (f ≫ π) j).symm.trans ((dim_open π (j ≫ f)).trans hd)
  have : SmoothOfRelativeDimension 1 (f ≫ π) := by
    apply Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
    exact ⟨sm,fun y => by exact_mod_cast ((f ≫ π).rdim_eq_dim y).trans hd'⟩
  obtain ⟨N,hN⟩ := Marked.geometric_marks (f ≫ π)
  refine ⟨N,fun D hc hn hdN => ?_⟩
  have hc' := hc.preimage f.continuous
  have he := image_preimage_eq D f.surjective
  have hn' : f ⁻¹' D ≠ univ := by
    intro h
    rw [h,image_univ,f.surjective.range_eq] at he
    exact hn he.symm
  have hfin := (Lang.curve_finite (f ≫ π) hc' hn').1
  have hncard : N ≤ (f ⁻¹' D).ncard := hdN.trans
    ((congrArg Set.ncard he).ge.trans (Set.ncard_image_le hfin))
  have sn := Lang.curve_snc (f ≫ π) hc' hn'
  have hres : Resolves π D f := ⟨hf.integral,hf.projective,hf.birat,sn⟩
  have hid : Resolves (f ≫ π) (f ⁻¹' D) (𝟙 Y) :=
    ⟨hf.integral,by rw [Category.id_comp]; exact hf.projective,Birat.id _,
      by rw [Category.id_comp]; exact sn⟩
  apply ((exceptional_valid π hc hn).big_iff hres).mp
  have hbig := ((exceptional_valid _ hc' hn').big_iff hid).mpr (hN _ hc' hn' hncard)
  rw [Category.id_comp] at hbig
  exact hbig

end DML
