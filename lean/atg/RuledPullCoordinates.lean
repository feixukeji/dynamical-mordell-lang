import RuledPolarization

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Picard

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem ruled_pull_coordinates {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p]
    (hp : p ≫ lineBase K = π)
    (s : source K ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    (y : source K) (hy : IsClosed {y}) (i : Sp K ⟶ source K) [IsClosedImmersion i]
    (_hi : i (default : Sp K) = y)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) (hc : f ≫ p = p ≫ g) :
    ∃ (m : ℤ) (N : (source K).Line),
      (((primeLine x)^m * p.lineMap N).Isomorphic (f.lineMap (primeLine x))) ∧
      (coverDegree g : ℤ)*m = (coverDegree f : ℤ) ∧
      m^2 * intersection π dim (primeLine x) (primeLine x) + 2*m*degree N =
        (coverDegree f : ℤ) * intersection π dim (primeLine x) (primeLine x) := by
  have hρ := Line.source_smooth K
  have := hρ.smooth
  have : IsProjective (lineBase K) := inferInstanceAs (IsProjective (ProjectiveLine.π (Sp K)))
  have hsur : Function.Surjective (⇑p) := fun y => ⟨s y, by
    rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hsur.denseRange⟩
  have : AlgebraicGeometry.IsIntegral (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) := inferInstance
  let S := primeLine x
  let Q := cartierLine (incl y).ker
  let F := p.lineMap Q
  have hSF : intersection π dim S F = 1 :=
    fibre_section_intersection π dim (lineBase K) hρ (dim_curve hρ) p hp s hs hx hr y hy
  have hFF : intersection π dim F F = 0 :=
    fibre_intersection_pull (lineBase K) π dim hρ p hp hy i Q
  have hF : (f.lineMap F).Isomorphic (F^(coverDegree g)) := by
    have hcomp : f.lineMap (p.lineMap Q) = p.lineMap (g.lineMap Q) := by
      change (f.lineMap.comp p.lineMap) Q = (p.lineMap.comp g.lineMap) Q
      rw [← Scheme.Hom.comp_lineMap, ← Scheme.Hom.comp_lineMap, hc]
    change (f.lineMap (p.lineMap Q)).Isomorphic ((p.lineMap Q)^(coverDegree g))
    rw [hcomp, ← map_pow]
    exact (p1_all_lines_polarized g hg rfl Q).pull p
  obtain ⟨N,m,hM⟩ := relative_picard_of_p1 π dim (lineBase K) hρ p hp s hs hx hr e he (f.lineMap S)
  have hA (T : X.Line) : intersection π dim (f.lineMap S) T =
      m * intersection π dim S T + degree N * intersection π dim F T := by
    rw [← intersection_iso_left π dim hM, intersection_mul_left,
      intersection_zpow_left, intersection_pulled_degree π dim (lineBase K) hρ p y hy N T]
  have hFS : intersection π dim F S = 1 := (intersection_comm π dim F S).trans hSF
  have hSF' : intersection π dim (f.lineMap S) F = m := by
    rw [hA F, hSF, hFF, mul_one, mul_zero, add_zero]
  have hproj := intersection_projection_formula π dim f hf S F
  rw [intersection_comm π dim (f.lineMap S) (f.lineMap F),
    intersection_iso_left π dim hF, intersection_comm π dim (F^(coverDegree g)) (f.lineMap S),
    ← zpow_natCast, intersection_zpow, hSF', hSF] at hproj
  have hproj' := intersection_projection_formula π dim f hf S S
  rw [hA (f.lineMap S), intersection_comm π dim S (f.lineMap S), hA S,
    intersection_comm π dim F (f.lineMap S), hSF', hFS] at hproj'
  refine ⟨m,N,hM,?_,?_⟩
  · simpa using hproj
  · linear_combination hproj'

end DML.ProjectivePlane
