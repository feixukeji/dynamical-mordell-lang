import FibreIntersectionDegree
import RelativeNumericalBasis

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {C : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral C] (q : C ⟶ Sp K) [IsProjective q]
    (hC : topologicalKrullDim C = 1)

include q hC in
theorem degree_nonneg_generated {L : C.Line} (hL : L.GloballyGenerated) : 0 ≤ degree L := by
  obtain ⟨s,hs,z,hz⟩ := hL.eff
  have hn : s ≠ 0 := fun e => hz.ne_zero (congrFun e z)
  rw [degree_eq_zeros q hC hs hn]
  exact Int.natCast_nonneg _

variable {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 B)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})

include dim w hp hs hx hr

set_option maxHeartbeats 1200000 in
theorem relative_coordinates_actual
    {L : X.Line} (m : ℤ) (N : B.Line) (hL : ((primeLine x)^m * p.lineMap N).Isomorphic L)
    {y : B} (hy : IsClosed {y}) :
    let S := primeLine x
    let F := p.lineMap (cartierLine (incl y).ker)
    intersection π dim L L = m^2 * intersection π dim S S + 2*m*degree N ∧
    intersection π dim L F = m ∧
    intersection π dim L S = m*intersection π dim S S + degree N := by
  classical
  have := IsProjective.isProper ρ
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  let i := pointOfClosedPoint ρ y hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  have hSF : intersection π dim S F = 1 :=
    fibre_section_intersection π dim ρ w (dim_curve w) p hp s hs hx hr y hy
  have hFF : intersection π dim F F = 0 :=
    fibre_intersection_pull ρ π dim w p hp hy i (cartierLine (incl y).ker)
  have hA (T : X.Line) : intersection π dim L T =
      m * intersection π dim S T + degree N * intersection π dim F T := by
    rw [← intersection_iso_left π dim hL, intersection_mul_left, intersection_zpow_left,
      intersection_pulled_degree π dim ρ w p y hy N T]
  have hLS : intersection π dim L S = m*intersection π dim S S + degree N := by
    rw [hA S,intersection_comm π dim F S,hSF,mul_one]
  have hLF : intersection π dim L F = m := by
    rw [hA F,hSF,hFF,mul_one,mul_zero,add_zero]
  refine ⟨?_,hLF,hLS⟩
  rw [hA L,intersection_comm π dim S L,intersection_comm π dim F L,hLS,hLF]
  ring

variable [CharZero K] (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (hneg : weight (primeLine x) x < 0)

include hf hneg

set_option backward.isDefEq.respectTransparency false in
omit [CharZero K] in
theorem negative_section_factor
    (hrel : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L) :
    ∃ g : B ⟶ B, g ≫ ρ = ρ ∧ f ≫ p = p ≫ g := by
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  let i := pointOfClosedPoint ρ y hy
  have hi : i ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  obtain ⟨H,hH⟩ := IsProjective.exists_isVeryAmple ρ
  let A := (f ≫ p).lineMap H
  obtain ⟨m,N,hA⟩ := hrel A
  obtain ⟨hAA,hAF,hAS⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx hr m N hA hy
  have hsq : intersection π dim (p.lineMap H) (p.lineMap H) = 0 := by
    rw [intersection_pulled_degree π dim ρ w p y hy H (p.lineMap H),
      fibre_intersection_pull ρ π dim w p hp hy i H,mul_zero]
  have hsq' : intersection π dim A A = 0 := by
    dsimp [A]
    rw [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply,intersection_projection_formula π dim f hf,
      hsq,mul_zero]
  have hgen := hH.globallyGenerated.pull (f ≫ p)
  have hSneg : intersection π dim S S < 0 := by
    rw [intersection_prime π dim hx]; exact hneg
  have hposS : 0 ≤ intersection π dim A S := by
    rw [intersection_comm π dim A S,intersection_prime π dim hx]
    have := IsProjective.of_isClosedImmersion (incl x)
    have := IsProjective.comp (incl x) π
    exact degree_nonneg_generated (incl x ≫ π) (locus_dim x hx) (hgen.pull (incl x))
  have hposF : 0 ≤ intersection π dim A F := by
    rw [intersection_comm π dim A F,fibre_intersection_degree ρ π dim w p hp hy i A]
    have : AlgebraicGeometry.IsIntegral (pullback p i : Scheme) := inferInstance
    have : IsProjective (pullback.snd p i) := IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
    exact degree_nonneg_generated (pullback.snd p i)
      (dim_curve (fibre_smoothn π dim ρ w p hp i)) (hgen.pull (pullback.fst p i))
  have hm : 0 ≤ m := hAF ▸ hposF
  have hm0 : m = 0 := by
    by_contra hne
    have hmp : 0 < m := lt_of_le_of_ne hm (Ne.symm hne)
    have h₁ : 0 ≤ m * (m * intersection π dim S S + degree N) :=
      mul_nonneg hm (hAS ▸ hposS)
    have h₂ : m*m*intersection π dim S S < 0 := mul_neg_of_pos_of_neg (mul_pos hmp hmp) hSneg
    rw [hsq'] at hAA
    nlinarith
  have hAF0 : intersection π dim A F = 0 := hAF.trans hm0
  exact fibre_degree_zero_factor π dim ρ w ρ w p hp s hs (f ≫ p)
    (by rw [Category.assoc,hp,hf]) H (ample_of_very hH) (by
      intro i hi
      have : IsClosedImmersion i := isClosedImmersion_of_comp_eq_id _ _ hi
      rw [← fibre_intersection_degree ρ π dim w p hp hy i A,intersection_comm π dim F A]
      exact hAF0)

end DML.Ramification
