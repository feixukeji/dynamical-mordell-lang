import ThreeSectionsMap
import RelativeFactor

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard

set_option backward.isDefEq.respectTransparency false in
theorem section_pair_intersection {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅
      ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (s t : B ⟶ X) [IsClosedImmersion s] [IsClosedImmersion t]
    (hs : s ≫ p = 𝟙 _) (ht : t ≫ p = 𝟙 _) :
    weight (primeLine (s (genericPoint B))) (s (genericPoint B)) +
      weight (primeLine (t (genericPoint B))) (t (genericPoint B)) =
      2*weight (primeLine (s (genericPoint B))) (t (genericPoint B)) := by
  classical
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have hsur : Function.Surjective (⇑p) := fun y => ⟨s y,by rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hsur.denseRange⟩
  have : AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) := inferInstance
  obtain ⟨hx,hrx⟩ := section_prime_data ρ w s
  obtain ⟨hz,hrz⟩ := section_prime_data ρ w t
  let S := primeLine (s (genericPoint B))
  let T := primeLine (t (genericPoint B))
  obtain ⟨N,m,hM⟩ := relative_picard_of_p1 π dim ρ w p hp s hs hx hrx e he T
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  obtain ⟨hTT,hTF,hTS⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx hrx m N hM hy
  have hTF1 := fibre_section_intersection π dim ρ w (dim_curve w) p hp t ht hz hrz y hy
  have hm : m = 1 := hTF.symm.trans hTF1
  rw [hm] at hTT hTS
  change weight S (s (genericPoint B)) + weight T (t (genericPoint B)) =
    2*weight S (t (genericPoint B))
  rw [← intersection_prime π dim hx,← intersection_prime π dim hz,← intersection_prime π dim hz]
  linarith

end DML.Ramification
