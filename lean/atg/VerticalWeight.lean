import CurveRamificationOrder

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
theorem degree_same_cut {k : Type} [Field k] [IsAlgClosed k] {X Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    (π : X ⟶ Sp k) [IsProjective π] (j : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion j] [IsClosedImmersion i]
    {A B : X.Line} (ha : A.IsVeryAmple π)
    {s t : X.Raw} (hj : Cut j B s) (hi : Cut i B t)
    (hy : topologicalKrullDim Y = 1) (hz : topologicalKrullDim Z = 1) :
    degree (j.lineMap A) = degree (i.lineMap A) := by
  classical
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.of_isClosedImmersion i
  have := IsProjective.comp j π
  have := IsProjective.comp i π
  have hay := ha.pull_immersion j
  have haz := ha.pull_immersion i
  have h := (((hj.eventually ha 1).and (hj.eventually ha A)).and
    ((hi.eventually ha 1).and (hi.eventually ha A))).and
    ((eventually_degree (j ≫ π) hy hay 1 (j.lineMap A)).and
      (eventually_degree (i ≫ π) hz haz 1 (i.lineMap A)))
  obtain ⟨n,⟨⟨h0,h1⟩,h2,h3⟩,h4,h5⟩ := h.exists
  simp only [mul_one, map_zpow, map_mul] at h0 h1 h2 h3 h4 h5
  omega

theorem degree_same_cut_ample {k : Type} [Field k] [IsAlgClosed k] {X Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    (π : X ⟶ Sp k) [IsProjective π] (j : Y ⟶ X) (i : Z ⟶ X)
    [IsClosedImmersion j] [IsClosedImmersion i]
    {A B : X.Line} (ha : A.IsAmple)
    {s t : X.Raw} (hj : Cut j B s) (hi : Cut i B t)
    (hy : topologicalKrullDim Y = 1) (hz : topologicalKrullDim Z = 1) :
    degree (j.lineMap A) = degree (i.lineMap A) := by
  have := IsProjective.isProper π
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.of_isClosedImmersion i
  have := IsProjective.comp j π
  have := IsProjective.comp i π
  obtain ⟨n,hn,ha'⟩ := ha.exists_isVeryAmple π
  have he := degree_same_cut π j i ha' hj hi hy hz
  rw [map_pow, map_pow, DML.Numeric.power_degree (j ≫ π) hy,
    DML.Numeric.power_degree (i ≫ π) hz] at he
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0) he

theorem weight_bounded_of_same_cut {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] (H B : X.Line) (hH : H.IsAmple)
    (V : Set X) (hv : ∀ x ∈ V, Order.height x = 1)
    (hc : ∀ x ∈ V, ∃ s : X.Raw, Cut (incl x) B s) :
    ∃ M : ℤ, ∀ x ∈ V, weight H x ≤ M := by
  classical
  by_cases hV : V.Nonempty
  · obtain ⟨x,hx⟩ := hV
    obtain ⟨s,hs⟩ := hc x hx
    refine ⟨weight H x,fun y hy => ?_⟩
    obtain ⟨t,ht⟩ := hc y hy
    exact (degree_same_cut_ample π (incl y) (incl x) hH ht hs
      (locus_dim y (hv y hy)) (locus_dim x (hv x hx))).le
  · exact ⟨0,fun x hx => (hV ⟨x,hx⟩).elim⟩

end DML.Ramification
