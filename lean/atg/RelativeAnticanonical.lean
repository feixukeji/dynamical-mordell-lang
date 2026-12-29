import SectionAdjunctionIntersection

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Numeric DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_anticanonical_p1 {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [IsDominant p] [GeometricallyIntegral p]
    (hpbase : p ≫ ρ = π) (hp : SmoothN p 1)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (y : B) (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (hi : i (IsLocalRing.closedPoint K) = y)
    (e : (pullback p i : Scheme) ≅ source K)
    (he : e.hom ≫ lineBase K = pullback.snd p i)
    [AlgebraicGeometry.IsIntegral (pullback p (incl y) : Scheme)]
    (dy : topologicalKrullDim (pullback p (incl y) : Scheme) = 1)
    {z : X} (hz : Order.height z = 1) (hz' : p z = y)
    {m : ℤ} {N : B.Line} (hK : ((primeLine x)^m * p.lineMap N).Isomorphic (canonical p)) :
    let S := primeLine x
    let F := p.lineMap (cartierLine (incl y).ker)
    m = -2 ∧ degree N = intersection π dim S S ∧
      intersection π dim (canonical p) (canonical p) = 0 ∧
      (- (1/2 : ℝ)) * (intersection π dim (canonical p) F : ℝ) = 1 ∧
      ((1/4 : ℝ)) * (intersection π dim (canonical p) (canonical p) : ℝ) = 0 ∧
      (- (1/2 : ℝ)) • primeDegree (canonical p) =
        primeDegree S - (((intersection π dim S S : ℤ) : ℝ) / 2) • primeDegree F := by
  classical
  have hrange : range (⇑i) = range (⇑(incl y)) := by
    rw [locus_range, hy.closure_eq]
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact mem_singleton_iff.mpr ((congrArg i
        (Subsingleton.elim a (IsLocalRing.closedPoint K))).trans hi)
    · intro hv
      exact ⟨IsLocalRing.closedPoint K, hi.trans (mem_singleton_iff.mp hv).symm⟩
  obtain ⟨u,hu,hu'⟩ := presentation_iso hrange
  have := hu
  have sq : IsPullback u i (incl y) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using hu'⟩
  have hk : i.ker = (incl y).ker := by
    simpa using ker_of_closed_pullback sq.flip
  have hKF : intersection π dim (canonical p) (p.lineMap (cartierLine (incl y).ker)) = -2 := by
    rw [← hk, intersection_comm π dim (canonical p)]
    exact relative_canonical_intersection_p1 π dim ρ hρ p hpbase
      ⟨1, hp.rdim⟩ i e he
  have hKS := relative_canonical_section_intersection π dim ρ hρ p hp hpbase s hs hx hr
  obtain ⟨hm,hn,hkk,hxi⟩ := relative_canonical_of_adjoint_intersections π dim ρ hρ p hpbase
    s hs hx hr y hy dy hz hz' hK hKF hKS
  dsimp only
  exact ⟨hm,hn,hkk,by rw [hKF]; norm_num,by rw [hkk]; norm_num,hxi⟩

end DML.Ramification
