import FibreIsoBaseIso
import SectionMapConstant

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem three_sections_trivialization {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π)
    (s₀ s₁ s₂ : B ⟶ X) [IsClosedImmersion s₀] [IsClosedImmersion s₁]
    (h₀ : s₀ ≫ p = 𝟙 _) (h₁ : s₁ ≫ p = 𝟙 _) (h₂ : s₂ ≫ p = 𝟙 _)
    (h01 : Disjoint (range (⇑s₀)) (range (⇑s₁)))
    (h02 : Disjoint (range (⇑s₀)) (range (⇑s₂)))
    (h12 : Disjoint (range (⇑s₁)) (range (⇑s₂)))
    (eη : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅
      ProjectiveLine (Sp B.Fn))
    (heη : eη.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (hF : ∀ (i : Sp K ⟶ B) [IsClosedImmersion i], i ≫ ρ = 𝟙 _ →
      ∃ e : (pullback p i : Scheme) ≅ source K, e.hom ≫ lineBase K = pullback.snd p i) :
    ∃ (b : X ⟶ source K) (e : X ≅ (pullback ρ (lineBase K) : Scheme)),
      e.hom ≫ pullback.fst ρ (lineBase K) = p ∧
      e.hom ≫ pullback.snd ρ (lineBase K) = b ∧
      ∃ k₁ k₂ : Sp K ⟶ source K,
        k₁ ≫ lineBase K = 𝟙 _ ∧ k₂ ≫ lineBase K = 𝟙 _ ∧
        s₁ ≫ b = ρ ≫ k₁ ∧ s₂ ≫ b = ρ ≫ k₂ := by
  classical
  obtain ⟨b,hbbase,hb⟩ := three_sections_map π dim ρ hρ p hp s₀ s₁ s₂ h₀ h₁ h₂ h01 h02 h12 eη heη
  obtain ⟨hx,hr⟩ := section_prime_data ρ hρ s₀
  have hb₁ := section_disjoint_line_trivial π dim s₀ s₁ hx hr h01
  have hb₂ := section_disjoint_line_trivial π dim s₀ s₂ hx hr h02
  have hL (s : B ⟶ X) (hs : s ≫ p = 𝟙 _) (ht : (s.lineMap (primeLine (s₀ (genericPoint B)))).Isomorphic 1) :
      ((s ≫ b).lineMap (lineBundle K)).Isomorphic 1 := by
    rw [Scheme.Hom.comp_lineMap]
    exact (hb.pull s).trans ht
  have hbase (s : B ⟶ X) (hs : s ≫ p = 𝟙 _) : (s ≫ b) ≫ lineBase K = ρ := by
    rw [Category.assoc, hbbase, ← hp, ← Category.assoc, hs, Category.id_comp]
  obtain ⟨k₁,hk₁,hb₁'⟩ := p1_map_constant_of_line_trivial ρ (dim_curve hρ)
    (s₁ ≫ b) (hbase s₁ h₁) (hL s₁ h₁ hb₁)
  obtain ⟨k₂,hk₂,hb₂'⟩ := p1_map_constant_of_line_trivial ρ (dim_curve hρ)
    (s₂ ≫ b) (hbase s₂ h₂) (hL s₂ h₂ hb₂)
  let r : X ⟶ (pullback ρ (lineBase K) : Scheme) := pullback.lift p b (hp.trans hbbase.symm)
  have hr₁ : r ≫ pullback.fst ρ (lineBase K) = p := pullback.lift_fst ..
  have hr₂ : r ≫ pullback.snd ρ (lineBase K) = b := pullback.lift_snd ..
  let q := pullback.fst ρ (lineBase K)
  have : IsProjective (lineBase K) := inferInstance
  have : IsSeparated q := inferInstance
  have : IsProper (r ≫ q) := by rw [hr₁]; exact IsProjective.isProper p
  have : IsProper r := IsProper.of_comp r q
  have : Smooth (lineBase K) := (Line.source_smooth K).smooth
  have : Smooth ρ := hρ.smooth
  have hsquare : IsPullback q (pullback.snd ρ (lineBase K)) ρ (lineBase K) := .of_hasPullback ..
  have : Smooth q := MorphismProperty.of_isPullback hsquare.flip inferInstance
  let τ := q ≫ ρ
  have : Smooth τ := inferInstance
  have hd (z : X) : τ.rdim (r z) ≤ π.rdim z := by
    dsimp only [τ]
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_baseChange hsquare.flip,
      (Line.source_smooth K).rdim, hρ.rdim, (rank_two π dim).rdim]
  have hgen' : IsIso (overFibreMap p q r hr₁ (B.fromSpecStalk (genericPoint B))) := by
    let _ : Field ↑(B.presheaf.stalk (genericPoint B)) := B.fieldGeneric
    let f : K →+* ↑(B.presheaf.stalk (genericPoint B)) := ρ.spOs _
    let _ : CharZero ↑(B.presheaf.stalk (genericPoint B)) :=
      charZero_of_injective_ringHom (f := f) (RingHom.injective f)
    exact section_product_fibre_iso π dim ρ p s₀ h₀ hx hr b hb r hr₁ hr₂
      (B.fromSpecStalk (genericPoint B)) eη heη
  have hgen : IsIso (overFibreMap p q r hr₁ (B.fromSpecResidueField (genericPoint B))) := by
    let y := genericPoint B
    let _ : Field (B.Os y) := B.fieldGeneric
    have : IsIso (B.residue y) := (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩
    let d : Spec (B.residueField y) ≅ Sp B.Fn := asIso (Spec.map (B.residue y))
    have hh := fibre_iso_of_base_iso p q r hr₁ (B.fromSpecStalk y) d hgen'
    exact hh
  have hcl (y : B) (hy : IsClosed {y}) :
      IsIso (overFibreMap p q r hr₁ (B.fromSpecResidueField y)) := by
    let i := pointOfClosedPoint ρ y hy
    have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
    have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ i hi
    obtain ⟨e,he⟩ := hF i hi
    have hh := section_product_fibre_iso π dim ρ p s₀ h₀ hx hr b hb r hr₁ hr₂ i e he
    let d : Spec (B.residueField y) ≅ Sp K :=
      asIso (Spec.map (residueFieldIsoBase ρ y hy).inv)
    have heq : d.hom ≫ i = B.fromSpecResidueField y := by
      dsimp only [d, i, pointOfClosedPoint]
      change (Spec.map (residueFieldIsoBase ρ y hy).inv ≫
        Spec.map (residueFieldIsoBase ρ y hy).hom) ≫ B.fromSpecResidueField y = _
      rw [← Spec.map_comp]
      simp
    rw [← heq]
    exact fibre_iso_of_base_iso p q r hr₁ i d hh
  have : IsIso r := iso_of_fibrewise_iso_curve π τ ρ hρ p q r hr₁ hd hgen hcl
  exact ⟨b,asIso r,hr₁,hr₂,k₁,k₂,hk₁,hk₂,hb₁',hb₂'⟩

end DML.Ramification
