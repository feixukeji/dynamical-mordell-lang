module

public import DenseReturn

/-! Spread a smooth restriction and its source open simultaneously.
This lets the nonsmooth values be controlled on the smaller field. -/
@[expose] public noncomputable section
namespace DML.Critical
open AlgebraicGeometry CategoryTheory Set Filter TopologicalSpace
open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Vojta.Geometry

variable {I : Type} [Preorder I] [OrderTop I] [Stages I]

theorem descend_smooth_chart {Z S : Tower I} [Z.Good]
    {q : ∀ a, Z.obj a ⟶ S.obj a} (hc : Z.Cartesian S q)
    (hl : ∀ a, LocallyOfFinitePresentation (q a))
    (f : Z.obj ⊤ ⟶ Z.obj ⊤) (hf : f ≫ q ⊤ = q ⊤)
    {U : Scheme.{0}} (i : U ⟶ Z.obj ⊤) [IsFP i] [IsOpenImmersion i]
    [Smooth (i ≫ f)] :
    ∀ᶠ a in stages I, ∀ g : Z.obj a ⟶ Z.obj a,
      Flat (Z.map (i := a) le_top) → AlgebraicGeometry.Surjective (Z.map (i := a) le_top) →
      Z.map le_top ≫ g = f ≫ Z.map le_top →
      ∀ z, g.SmoothAt (Z.map le_top (i z)) := by
  obtain ⟨a,ha,he⟩ := (Tower.descendsWith_of_spreads (X := Z) @IsOpenImmersion
    (f := i) (inferInstance : IsOpenImmersion i)).family.exists_stage
  obtain ⟨W,j,hj,hfp,ho,e,eq⟩ := he ha
  cases e
  cases eq
  have := hj.good hfp
  have hca := hc.after ha
  have hla (a' : Tower.After ha) : LocallyOfFinitePresentation (q a'.val) := hl _
  have hlj (a' : Tower.After ha) :
      LocallyOfFinitePresentation (j a' ≫ q a'.val) := by have := hfp a'; infer_instance
  have hv := hca.descends_with hla (hj.comp hca) hlj (j ⊤ ≫ f)
    (by rw [Category.assoc]; exact congrArg (j ⊤ ≫ ·) hf) @Smooth inferInstance
  apply (Tower.eventually_after ha).mpr
  filter_upwards [hv] with b hb
  obtain ⟨v,_,pb,hov⟩ := hb
  intro g hflat hsur hg
  have hjb := hj (le_top (a := b))
  have : Flat (W.map (i := b) le_top) := MorphismProperty.of_isPullback hjb.flip hflat
  have : AlgebraicGeometry.Surjective (W.map (i := b) le_top) :=
    MorphismProperty.of_isPullback hjb.flip hsur
  have := Flat.epi_of_flat_of_surjective (W.map (i := b) le_top)
  have heq : j b ≫ g = v := by
    rw [← cancel_epi (W.map (i := b) le_top),← Category.assoc,hjb.w,pb.w,Category.assoc]
    exact congrArg (j ⊤ ≫ ·) hg

  have : IsOpenImmersion (j b) := ho b
  have : Smooth (j b ≫ g) := by rw [heq]; exact hov
  intro z
  have h : g.SmoothAt (j b (W.map le_top z)) :=
    Scheme.Hom.SmoothAt.of_open ((j b ≫ g).smoothAt _)
  rw [← Scheme.Hom.comp_apply,hjb.w,Scheme.Hom.comp_apply] at h
  exact h

theorem descend_closed {Z : Tower I} [Z.Good] [IsLocallyNoetherian (Z.obj ⊤)]
    {T : Set (Z.obj ⊤)} (ht : IsClosed T) :
    ∀ᶠ a in stages I, ∃ E : Set (Z.obj a), IsClosed E ∧ Z.map le_top ⁻¹' E = T := by
  let D := Scheme.IdealSheafData.vanishingIdeal (X := Z.obj ⊤) ⟨T,ht⟩
  filter_upwards [Tower.descends_ideal (X := Z) D.fg] with a hb
  obtain ⟨E,_,hE⟩ := hb
  refine ⟨E.support,E.support.isClosed,?_⟩
  have hh := E.support_comap (Z.map (i := a) le_top)
  rw [hE] at hh
  exact (congrArg (fun C : Closeds (Z.obj ⊤) => (C : Set (Z.obj ⊤))) hh.symm).trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)


theorem descend_critical (S : Tower I) [S.Good]
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (π : X ⟶ S.obj ⊤) [IsFP π] [IsQuasiProjective π] [Smooth π]
    (f : X ⟶ X) (hf : f ≫ π = π) (u : sectionsOf π)
    {T Y : Set X} (ht : IsClosed T) (hy : IsClosed Y) :
    ∀ᶠ i in stages I, ∃ (Z : Scheme.{0}) (q : Z ⟶ S.obj i) (j : X ⟶ Z)
      (g : Z ⟶ Z) (v : sectionsOf q) (B E : Set Z),
      IsQuasiProjective q ∧ Smooth q ∧ IsPullback j π q (S.map le_top) ∧
      g ≫ q = q ∧ j ≫ g = f ≫ j ∧ S.map le_top ≫ v.val = u.val ≫ j ∧
      IsClosed B ∧ j ⁻¹' B = Y ∧ IsClosed E ∧ j ⁻¹' E = T ∧
      (Flat j → AlgebraicGeometry.Surjective j → ∀ z, f.SmoothAt z → g.SmoothAt (j z)) := by
  obtain ⟨i,hi,he⟩ := (Tower.descendsWith_of_spreads (X := S) @IsQuasiProjective
    (f := π) (inferInstance : IsQuasiProjective π)).family.exists_stage
  obtain ⟨Z,q,hcart,hfp,hqp,e,eq⟩ := he hi
  cases e
  cases eq
  have := hcart.good hfp
  have hl (a) := (hfp a).toLocallyOfFinitePresentation
  let U : (Z.obj ⊤).Opens := ⟨{z | f.SmoothAt z},
    isOpen_iff_mem_nhds.mpr fun _ hz => Scheme.Hom.SmoothAt.eventually hz⟩
  have : IsFP U.ι := ⟨⟩
  have : Smooth (U.ι ≫ f) := Scheme.Hom.smooth_iff_forall_smoothAt.mpr
    fun z => (U.ι.smoothAt z).comp z.property
  have hchart := descend_smooth_chart hcart hl f hf U.ι
  have hsm := hcart.spread @Smooth hl inferInstance
  have hend := hcart.descends hl hcart.natural f hf
  have hpt := hcart.descends hl (Tower.cartesian_id (S.after hi)).natural u.val u.property
  apply (Tower.eventually_after hi).mpr
  filter_upwards [hchart,hsm,hend,hpt,descend_closed (Z := Z) hy,
    descend_closed (Z := Z) ht] with a hc hs hg hv hb hE
  obtain ⟨g,hg,heq⟩ := hg
  obtain ⟨v,hv,hve⟩ := hv
  obtain ⟨B,hb,heB⟩ := hb
  obtain ⟨E,hE,heE⟩ := hE
  refine ⟨Z.obj a,q a,Z.map le_top,g,⟨v,hv⟩,B,E,hqp a,hs,hcart le_top,hg,heq,hve,
    hb,heB,hE,heE,?_⟩
  exact fun h₁ h₂ z hz => hc g h₁ h₂ heq ⟨z,hz⟩

end DML.Critical
