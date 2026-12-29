import RulingVerticalFactor
import RelativePicardP1
import IntersectionProjectionFormula
import NegativeSectionUnique

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem ruling_factor_after_one_or_two {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    (e : (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) ≅
      ProjectiveLine (Sp B.Fn))
    (he : e.hom ≫ ProjectiveLine.π _ = pullback.snd p (B.fromSpecStalk (genericPoint B)))
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π) :
    (∃ b : B ⟶ B, b ≫ ρ = ρ ∧ f ≫ p = p ≫ b) ∨
    (∃ b : B ⟶ B, b ≫ ρ = ρ ∧ (f ≫ f) ≫ p = p ≫ b) := by
  classical
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have : AlgebraicGeometry.Surjective p := geometrically_integral_surjective p
  have : IsDominant p := ⟨p.surjective.denseRange⟩
  have : AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme) := inferInstance
  obtain ⟨hx,hr⟩ := section_prime_data ρ w s
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  let S := primeLine (s (genericPoint B))
  let A := cartierLine (incl y).ker
  let F := p.lineMap A
  have hrel (L : X.Line) : ∃ (m : ℤ) (N : B.Line), (S^m * p.lineMap N).Isomorphic L := by
    obtain ⟨N,m,hL⟩ := relative_picard_of_p1 π dim ρ w p hp s hs hx hr e he L
    exact ⟨m,N,hL⟩
  let i := pointOfClosedPoint ρ y hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have hFF : intersection π dim F F = 0 :=
    fibre_intersection_pull ρ π dim w p hp hy i A
  let L := f.lineMap F
  let M := f.lineMap L
  obtain ⟨m,N,hL⟩ := hrel L
  obtain ⟨n,N',hM⟩ := hrel M
  obtain ⟨hLL,hLF,hLS⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx hr m N hL hy
  obtain ⟨hMM,hMF,hMS⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx hr n N' hM hy
  by_cases hm : m = 0
  · left
    have hN : L.Isomorphic (p.lineMap N) := by rw [hm,zpow_zero,one_mul] at hL; exact hL.symm
    exact ruling_factor_of_vertical_pull π dim ρ w p hp s hs f hf hy N hN
  · have hL0 : intersection π dim L L = 0 := by
      dsimp [L]; rw [intersection_projection_formula π dim f hf,hFF,mul_zero]
    have hM0 : intersection π dim M M = 0 := by
      dsimp only [M]; rw [intersection_projection_formula π dim f hf,hL0,mul_zero]
    have hmrel : m*intersection π dim S S + 2*degree N = 0 := by
      rw [hL0] at hLL
      change 0 = m^2*intersection π dim S S+2*m*degree N at hLL
      apply (mul_eq_zero.mp (show m*(m*intersection π dim S S+2*degree N)=0 by nlinarith)).resolve_left hm
    have hn : n = 0 := by
      by_contra! hn
      rw [hM0] at hMM
      change 0 = n^2*intersection π dim S S+2*n*degree N' at hMM
      have hnrel : n*intersection π dim S S+2*degree N' = 0 :=
        (mul_eq_zero.mp (show n*(n*intersection π dim S S+2*degree N')=0 by nlinarith)).resolve_left hn
      have hLM : intersection π dim L M = m*(n*intersection π dim S S+degree N')+degree N*n := by
        rw [← intersection_iso_left π dim hL,intersection_mul_left,intersection_zpow_left,
          intersection_pulled_degree π dim ρ w p y hy N,
          intersection_comm π dim S M,intersection_comm π dim F M,hMS,hMF]
      have hproj : intersection π dim L M = (coverDegree f:ℤ)*m := by
        change intersection π dim (f.lineMap F) (f.lineMap L) = _
        rw [intersection_projection_formula π dim f hf,intersection_comm π dim F L,hLF]
      have hp : 0 < coverDegree f := finite_cover_degree_pos f
      have hzero : 2*intersection π dim L M = 0 := by
        rw [hLM]
        nlinarith [congrArg (fun t : ℤ => n*t) hmrel,congrArg (fun t : ℤ => m*t) hnrel]
      rw [hproj] at hzero
      exact hm ((mul_eq_zero.mp (show (coverDegree f:ℤ)*m=0 by omega)).resolve_left (by exact_mod_cast hp.ne'))
    right
    have hN : M.Isomorphic (p.lineMap N') := by rw [hn,zpow_zero,one_mul] at hM; exact hM.symm
    apply ruling_factor_of_vertical_pull π dim ρ w p hp s hs (f≫f) (by rw [Category.assoc,hf,hf]) hy N'
    rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply]
    exact hN

end DML.Ramification
