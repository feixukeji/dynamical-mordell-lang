import P1DegreeLineIso
import NegativeSectionUnique
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Picard

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem negative_section_affine_complement {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ lineBase K = π)
    (e : (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) ≅
      ProjectiveLine (Sp (source K).Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p ((source K).fromSpecStalk (genericPoint (source K))))
    {x : X} (hx : x ∈ NegativePrime X) {y : source K} (hy : IsClosed {y}) :
    ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X) = (closure {x} ∪ (⇑p) ⁻¹' {y})ᶜ := by
  classical
  let ρ := lineBase K
  let w := Line.source_smooth K
  have : IsProjective ρ := inferInstanceAs (IsProjective (lineBase K))
  have := IsProjective.isProper ρ
  have := IsProjective.isProper π
  have : AlgebraicGeometry.Surjective p := geometrically_integral_surjective p
  have : IsDominant p := ⟨p.surjective.denseRange⟩
  obtain ⟨s,_,hs,hsx⟩ := negative_prime_is_section π dim ρ w p hp e he hx.1 hx.2
  obtain ⟨hx',hr'⟩ := section_prime_data ρ w s
  have : AlgebraicGeometry.IsIntegral (pullback p ((source K).fromSpecStalk (genericPoint (source K))) : Scheme) :=
    inferInstance
  obtain ⟨H,hH⟩ := IsProjective.exists_isAmple π
  let S := primeLine x
  let A := cartierLine (incl y).ker
  let F := p.lineMap A
  obtain ⟨N,m,hL0⟩ := relative_picard_of_p1 π dim ρ w p hp s hs hx' hr' e he H
  obtain ⟨_,hHF,hHS⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx' hr' m N hL0 hy
  rw [hsx] at hL0 hHS
  change (S^m * p.lineMap N).Isomorphic H at hL0
  change intersection π dim H F = m at hHF
  change intersection π dim H S = m * intersection π dim S S + degree N at hHS
  let i := pointOfClosedPoint ρ y hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) := inferInstance
  have : IsProjective (pullback.snd p i) := IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  have : IsClosedImmersion (pullback.fst p i) := inferInstance
  have hm : 0 < m := by
    rw [← hHF,intersection_comm, fibre_intersection_degree ρ π dim w p hp hy i H]
    exact ample_degree_pos (fibre_smoothn π dim ρ w p hp i) (hH.pull_affine _)
  have hn : 0 < degree N := by
    have hh : 0 < intersection π dim H S := by
      rw [intersection_comm,intersection_prime π dim hx.1]
      exact weight_pos x π hx.1 hH
    rw [intersection_prime π dim hx.1] at hHS
    nlinarith [mul_neg_of_pos_of_neg hm hx.2]
  have hdeg : degree (A^(degree N)) = degree N := by
    rw [Numeric.curve_degree_zpow ρ (dim_curve w),closed_point_degree ρ w (dim_curve w) y hy,mul_one]
  have hNA : N.Isomorphic (A^(degree N)) := p1_line_iso_of_degree hdeg.symm
  have hL := ((LineBundle.Isomorphic.refl (S^m)).mul (hNA.pull p)).symm.trans hL0
  rw [map_zpow] at hL
  change (S^m * F^(degree N)).Isomorphic H at hL
  let m' := m.toNat
  let n' := (degree N).toNat
  have hm' : 0 < m' := by dsimp [m']; omega
  have hn' : 0 < n' := by dsimp [n']; omega
  rw [← Int.toNat_of_nonneg hm.le,← Int.toNat_of_nonneg hn.le,zpow_natCast,zpow_natCast] at hL
  have hA : (S^m' * F^n').IsAmple := hH.of_isomorphic hL.symm
  have hcut := prime_curve_cut π dim x hx.1
  have hcutA := closed_point_cut ρ w (dim_curve w) y hy
  let a := primeEquation x ^ m' * (p.rawMap (cartierSection (incl y).ker)) ^ n'
  have hreg : (S^m' * F^n').Reg a :=
    (hcut.reg.pow m').mul ((hcutA.reg.pull p).pow n')
  refine ⟨X.unitOpen a,hA.isAffineOpen π hreg,?_⟩
  ext t
  change t ∈ X.unitOpen a ↔ t ∉ closure {x} ∪ (⇑p) ⁻¹' {y}
  rw [hreg.mem_unitOpen]
  dsimp [a]
  rw [IsUnit.mul_iff,isUnit_pow_iff hm'.ne',
    isUnit_pow_iff hn'.ne',prime_equation_unit (rank_two π dim) hx.1,
    p.isUnit_rawMap,hcutA.toCuts.isUnit_iff,(incl y).mem_support_ker,locus_range,hy.closure_eq]
  simp

end DML.ProjectivePlane
