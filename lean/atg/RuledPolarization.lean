import RuledNumericalPolarization

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Picard

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem ruled_polarization {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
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
    (hi : i (default : Sp K) = y)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : source K ⟶ source K) [IsFinite g] [IsDominant g]
    (hg : g ≫ lineBase K = lineBase K) (hc : f ≫ p = p ≫ g)
    {d : ℕ} (hd : coverDegree g = d) (hfd : coverDegree f = d^2) :
    ∀ L : X.Line, (f.lineMap L).Isomorphic (L^d) := by
  have hρ := Line.source_smooth K
  have := hρ.smooth
  have : IsProjective (lineBase K) := inferInstanceAs (IsProjective (ProjectiveLine.π (Sp K)))
  have hsur : Function.Surjective (⇑p) := fun y => ⟨s y, by
    rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hsur.denseRange⟩
  have : AlgebraicGeometry.IsIntegral (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) := inferInstance
  have hsd : 0 < d := hd ▸ finite_cover_degree_pos g
  let S := primeLine x
  let Q := cartierLine (incl y).ker
  let F := p.lineMap Q
  have hSF : intersection π dim S F = 1 :=
    fibre_section_intersection π dim (lineBase K) hρ (dim_curve hρ) p hp s hs hx hr y hy
  have hFF : intersection π dim F F = 0 := by
    have hy' : IsClosed {i (default : Sp K)} := hi ▸ hy
    subst y
    exact fibre_intersection_pull (lineBase K) π dim hρ p hp hy i Q
  have hF : (f.lineMap F).Isomorphic (F^d) := by
    have hcomp : f.lineMap (p.lineMap Q) = p.lineMap (g.lineMap Q) := by
      change (f.lineMap.comp p.lineMap) Q = (p.lineMap.comp g.lineMap) Q
      rw [← Scheme.Hom.comp_lineMap, ← Scheme.Hom.comp_lineMap, hc]
    change (f.lineMap (p.lineMap Q)).Isomorphic ((p.lineMap Q)^d)
    rw [hcomp, ← map_pow]
    exact (p1_all_lines_polarized g hg hd Q).pull p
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
    intersection_iso_left π dim hF, intersection_comm π dim (F^d) (f.lineMap S),
    ← zpow_natCast, intersection_zpow, hSF', hSF, hfd, Nat.cast_pow] at hproj
  have hm : m = (d:ℤ) := by
    have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hsd.ne'
    apply mul_left_cancel₀ hd'
    nlinarith only [hproj]
  have hproj' := intersection_projection_formula π dim f hf S S
  rw [hA (f.lineMap S), intersection_comm π dim S (f.lineMap S), hA S,
    intersection_comm π dim F (f.lineMap S), hSF', hFS, hfd, Nat.cast_pow] at hproj'
  have hN : degree N = 0 := by
    rw [hm] at hproj'
    have hh : (2 * (d:ℤ)) * degree N = 0 := by
      linear_combination hproj'
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)
  obtain ⟨n,hn⟩ := p1_cyclic K N
  change ((lineBundle K)^n).Isomorphic N at hn
  have hn' := degree_congr (lineBase K) (Line.source_dim K) hn
  rw [DML.Numeric.curve_degree_zpow (lineBase K) (Line.source_dim K),
    lineBundle, degree_relO1_line, mul_one, hN] at hn'
  have hn0 : n = 0 := hn'
  have hNiso : (1 : (source K).Line).Isomorphic N := by
    simpa [hn0] using hn
  have hS : (f.lineMap S).Isomorphic (S^d) := by
    rw [hm] at hM
    have hh : (S^(d:ℤ) * p.lineMap N).Isomorphic (S^d) := by
      have := hNiso.symm.pull p
      rw [map_one] at this
      simpa using ((LineBundle.Isomorphic.refl (S^(d:ℤ))).mul this)
    exact hM.symm.trans hh
  intro L
  obtain ⟨N',m',hL⟩ := relative_picard_of_p1 π dim (lineBase K) hρ p hp s hs hx hr e he L
  exact p1_relative_polarization p f g hc hg hd hS m' N' hL

end DML.ProjectivePlane
