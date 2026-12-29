import NegativeSectionRecognition
import NegativeCurvePeriod

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

theorem geometrically_integral_surjective {X B : Scheme.{0}} (p : X ⟶ B)
    [GeometricallyIntegral p] : AlgebraicGeometry.Surjective p := by
  refine ⟨fun y => ?_⟩
  have sq : IsPullback (p.fiberι y) (p.fiberToSpecResidueField y)
      p (B.fromSpecResidueField y) := .of_hasPullback ..
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
  have hz := (p.range_fiberι y).le ⟨genericPoint (p.fiber y),rfl⟩
  exact ⟨_,hz⟩

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (eη : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅
      ProjectiveLine (Sp B.Fn))
    (heη : eη.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))

include dim w hp heη

set_option backward.isDefEq.respectTransparency false in
theorem negative_prime_is_section {z : X} (hz : Order.height z = 1)
    (hn : weight (primeLine z) z < 0) :
    ∃ s : B ⟶ X, IsClosedImmersion s ∧ s ≫ p = 𝟙 _ ∧ s (genericPoint B) = z := by
  have : AlgebraicGeometry.Surjective p := geometrically_integral_surjective p
  have : IsDominant p := ⟨p.surjective.denseRange⟩
  have : IsIso (incl z ≫ p) :=
    negative_horizontal_degree_one π dim ρ w p hp eη heη hz hn
  let s := inv (incl z ≫ p) ≫ incl z
  refine ⟨s,inferInstance,?_,?_⟩
  · change (inv (incl z ≫ p) ≫ incl z) ≫ p = 𝟙 _
    rw [Category.assoc,IsIso.inv_hom_id]
  · change (incl z) ((inv (incl z ≫ p)) (genericPoint B)) = z
    rw [(inv (incl z ≫ p)).genericPoint_map,locus_generic]

theorem negative_prime_unique_on_ruling {x y : X}
    (hx : x ∈ NegativePrime X) (hy : y ∈ NegativePrime X) : x = y := by
  classical
  obtain ⟨s,_,hs,rfl⟩ := negative_prime_is_section π dim ρ w p hp eη heη hx.1 hx.2
  obtain ⟨t,_,ht,rfl⟩ := negative_prime_is_section π dim ρ w p hp eη heη hy.1 hy.2
  by_contra hne
  have he := section_pair_intersection π dim ρ w p hp eη heη s t hs ht
  have hpos := distinct_prime_nonnegative π dim hx.1 hy.1 hne
  linarith [hx.2,hy.2]

theorem negative_prime_total_invariant_on_ruling
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {x : X} (hx : x ∈ NegativePrime X) :
    f x = x ∧ (⇑f) ⁻¹' {x} = {x} := by
  have he := negative_prime_unique_on_ruling π dim ρ w p hp eη heη
    ((negative_forward π dim f hf) hx) hx
  exact ⟨he,by simpa only [he] using negative_preimage_unique π dim f hf hx⟩

end DML.Ramification
