import SectionProductFibreIso

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set DML.ProjectivePlane
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem three_sections_product_iso {K : Type} [Field K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] (hpbase : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (b : X ⟶ source K) (hbbase : b ≫ lineBase K = π)
    (hb : (b.lineMap (lineBundle K)).Isomorphic (primeLine x))
    (hgen : ∃ e : (pullback p (B.fromSpecResidueField (genericPoint B)) : Scheme) ≅
        source (B.residueField (genericPoint B)),
      e.hom ≫ lineBase _ = pullback.snd p (B.fromSpecResidueField (genericPoint B)))
    (hcl : ∀ y : B, IsClosed {y} →
      ∃ e : (pullback p (B.fromSpecResidueField y) : Scheme) ≅ source (B.residueField y),
        e.hom ≫ lineBase _ = pullback.snd p (B.fromSpecResidueField y)) :
    ∃ e : X ≅ (pullback ρ (lineBase K) : Scheme),
      e.hom ≫ pullback.fst ρ (lineBase K) = p ∧
      e.hom ≫ pullback.snd ρ (lineBase K) = b := by
  classical
  let q := pullback.fst ρ (lineBase K)
  let r : X ⟶ (pullback ρ (lineBase K) : Scheme) :=
    pullback.lift p b (hpbase.trans hbbase.symm)
  have hr₁ : r ≫ q = p := pullback.lift_fst ..
  have hr₂ : r ≫ pullback.snd ρ (lineBase K) = b := pullback.lift_snd ..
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
  have hfib (y : B) (e : (pullback p (B.fromSpecResidueField y) : Scheme) ≅
      source (B.residueField y))
      (he : e.hom ≫ lineBase _ = pullback.snd p (B.fromSpecResidueField y)) :
      IsIso (overFibreMap p q r hr₁ (B.fromSpecResidueField y)) := by
    let f : K →+* IsLocalRing.ResidueField ↑(B.presheaf.stalk y) :=
      (IsLocalRing.residue _).comp (ρ.spOs y)
    let _ : CharZero (IsLocalRing.ResidueField ↑(B.presheaf.stalk y)) :=
      charZero_of_injective_ringHom (f := f) (RingHom.injective f)
    exact section_product_fibre_iso π dim ρ p s hs hx hr b hb r hr₁ hr₂
      (B.fromSpecResidueField y) e he
  obtain ⟨eg,heg⟩ := hgen
  have hrg := hfib (genericPoint B) eg heg
  have hrc (y : B) (hy : IsClosed {y}) : IsIso (overFibreMap p q r hr₁ (B.fromSpecResidueField y)) := by
    obtain ⟨e,he⟩ := hcl y hy
    exact hfib y e he
  have : IsIso r := iso_of_fibrewise_iso_curve π τ ρ hρ p q r hr₁ hd hrg hrc
  exact ⟨asIso r,hr₁,hr₂⟩

end DML.Ramification
