import RelativeFactor
import RelativePicardP1

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Picard

variable {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (ρ : B ⟶ Sp K) [IsProjective ρ]
    (w : SmoothN ρ 1) (p : X ⟶ B) [IsProjective p] (hp : p ≫ ρ = π)

include w hp

include π in
omit [AlgebraicGeometry.IsIntegral X] hp in
theorem horizontal_weight_pos {H : B.Line} (ha : H.IsAmple)
    {x : X} (hx : Order.height x = 1) (hpx : p x = genericPoint B) :
    0 < weight (p.lineMap H) x := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := IsProjective.isProper p
  have := IsProjective.of_isClosedImmersion (incl x)
  have := IsProjective.comp (incl x) π
  let q := incl x ≫ π
  let u := incl x ≫ p
  have := IsProjective.isProper q
  have : IsProper u := by dsimp [u]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace q
  have hg : u (genericPoint (locus x)) = genericPoint B := by
    change p (incl x (genericPoint (locus x))) = _
    rw [locus_generic,hpx]
  have : IsDominant u := ⟨fun y => (genericPoint_specializes y).mem_closed
    isClosed_closure (subset_closure ⟨_,hg⟩)⟩
  obtain ⟨z,_,hz⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (univ : Set (locus x)).Nonempty)
  have hzc : IsClosed {u z} := by simpa using u.isClosedMap _ hz
  have hgn : ¬ IsClosed {genericPoint B} := by
    intro he
    have hh := Scheme.dim_eq_height (x := genericPoint B) (fun y => genericPoint_specializes y)
    rw [dim_curve w,height_zero_of_closed he] at hh
    exact (by decide : (1 : WithBot ℕ∞) ≠ 0) hh
  have hsep : ¬ u z ⤳ u (genericPoint (locus x)) := by
    intro he
    have h' := he.mem_closed hzc (mem_singleton _)
    rw [hg] at h'
    exact hgn ((mem_singleton_iff.mp h').symm ▸ hzc)
  have hne := DML.Numeric.degree_ne_of_separated q (locus_dim x hx) u ha _ _ hsep
  have hH : 0 < degree H := by
    obtain ⟨n,hn,ha'⟩ := ha.exists_isVeryAmple ρ
    have h := degree_pos ρ (dim_curve w) ha'
    rw [DML.Numeric.power_degree ρ (dim_curve w)] at h
    exact pos_of_mul_pos_right h (Int.natCast_nonneg _)
  have hnn := pull_nonneg ρ (dim_curve w) q (locus_dim x hx) u hH.le
  simpa only [weight,u,Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] using
    (lt_of_le_of_ne hnn hne.symm)

variable [Smooth π] (dim : topologicalKrullDim X = 2) [Smooth p] [GeometricallyIntegral p]
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    (hneg : weight (primeLine x) x < 0)

include dim hs hx hr hneg

theorem horizontal_distinct_positive {z : X} (hz : Order.height z = 1)
    (hpx : p z = genericPoint B) (hn : z ≠ x) {m : ℤ} {N : B.Line}
    (hL : ((primeLine x)^m * p.lineMap N).Isomorphic (primeLine z)) :
    0 < weight (primeLine z) z := by
  have := IsProjective.isProper ρ
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set B).Nonempty)
  let S := primeLine x
  let F := p.lineMap (cartierLine (incl y).ker)
  obtain ⟨hAA,hAF,hAS⟩ := relative_coordinates_actual π dim ρ w p hp s hs hx hr m N hL hy
  have hSneg : intersection π dim S S < 0 := by rw [intersection_prime π dim hx]; exact hneg
  have hposS : 0 ≤ intersection π dim (primeLine z) S := by
    rw [intersection_prime π dim hz]
    exact distinct_prime_nonnegative π dim hx hz hn.symm
  obtain ⟨H,hH⟩ := IsProjective.exists_isAmple ρ
  have ht := horizontal_weight_pos π ρ w p hH hz hpx
  rw [pulled_degree_multiple π ρ w p hy H hz,← intersection_prime π dim hz F,hAF] at ht
  have hdegH : 0 < degree H := by
    obtain ⟨n,hn,hH'⟩ := hH.exists_isVeryAmple ρ
    have he := degree_pos ρ (dim_curve w) hH'
    rw [DML.Numeric.power_degree ρ (dim_curve w)] at he
    exact pos_of_mul_pos_right he (Int.natCast_nonneg _)
  have hm : 0 < m := pos_of_mul_pos_right ht hdegH.le
  have h₁ : 0 ≤ m*(m*intersection π dim S S + degree N) :=
    mul_nonneg hm.le (hAS ▸ hposS)
  have h₂ : m*m*intersection π dim S S < 0 := mul_neg_of_pos_of_neg (mul_pos hm hm) hSneg
  rw [intersection_prime π dim hz] at hAA
  nlinarith

end DML.Ramification
