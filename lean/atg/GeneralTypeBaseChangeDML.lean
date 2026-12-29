import CurveGeneralTypeChange
import ContractionVisits

noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Vojta.Geometry Ramification

variable {K L : Type} [Field K] [Field L] [CharZero L]
    {X B : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π] (dim : topologicalKrullDim X ≤ 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] [Smooth ρ] [GeometricallyIntegral ρ]
    (w : SmoothN ρ 1) (hbig : Big (canonical ρ))
    (p : X ⟶ B) [IsDominant p] (hp : p ≫ ρ = π)
    (f : X ⟶ X) (hf : f ≫ π = π)
    (e : Sp L ⟶ Sp K) (fg : (⊤ : IntermediateField ℚ L).FG)

include dim w hbig hp hf fg

theorem general_type_base_change_dml : SchemeDML (Extension.baseMap π f hf e) := by
  let j := pullback.fst π e
  let q := pullback.snd π e
  let k := pullback.fst ρ e
  let r := pullback.snd ρ e
  let t := Extension.contractionBase π ρ p hp e
  have sx : IsPullback j q π e := .of_hasPullback ..
  have sb : IsPullback k r ρ e := .of_hasPullback ..
  have ht₁ : t ≫ k = j ≫ p := Extension.contractionBase_fst ..
  have ht₂ : t ≫ r = q := Extension.contractionBase_snd ..
  have st' : IsPullback t j k p := IsPullback.of_right
    (by rw [ht₂,hp]; exact sx.flip) ht₁ sb.flip
  have st : IsPullback j t p k := st'.flip
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have : IsProper (p ≫ ρ) := by rw [hp]; infer_instance
  have : IsProper p := IsProper.of_comp p ρ
  have : AlgebraicGeometry.Surjective p := surjective_of_isDominant_of_isClosed_range p
    p.isClosedMap.isClosed_range
  have : AlgebraicGeometry.Surjective t := MorphismProperty.of_isPullback st inferInstance
  have : IsProjective q := IsProjective.of_isPullback sx inferInstance
  have : IsProjective r := IsProjective.of_isPullback sb inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have := GeometricallyIntegral.isIntegral_of_subsingleton r
  have wr : SmoothN r 1 := ⟨inferInstance,fun z =>
    (Scheme.Hom.rdim_baseChange sb z).trans (w.rdim _)⟩
  have hb := curve_big_base_change ρ w hbig r k e sb
  have hg := curve_geom_general r wr hb
  exact general_type_base_dml q ((Extension.dimension π e j q sx).le.trans dim)
    r (dim_curve wr) hg t ht₂ _ (Extension.over π f hf e) fg

end DML
