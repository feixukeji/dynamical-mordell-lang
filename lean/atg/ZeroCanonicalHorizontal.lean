import ZeroCanonicalDisjoint
import VerticalPicard

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    {y : B} (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (CategoryTheory.Limits.pullback p i : Scheme) ≅ source K)
    (he : e.hom ≫ lineBase K = CategoryTheory.Limits.pullback.snd p i)
    (hrel : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L)

include dim w hp hs hx hr hy he hrel


set_option backward.isDefEq.respectTransparency false in
theorem zero_canonical_horizontal {z : X} (hz : z ∈ ZeroPrime (canonical p)) :
    p z = genericPoint B := by
  classical
  have := IsProjective.isProper ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  have := LocallyOfFiniteType.jacobsonSpace ρ
  have hsur : Function.Surjective (⇑p) := fun y => ⟨s y,by rw [← Scheme.Hom.comp_apply,hs]; rfl⟩
  have : IsDominant p := ⟨hsur.denseRange⟩
  obtain ⟨_,_,hKF⟩ := relative_canonical_coordinates π dim ρ w p hp s hs hx hr hy i e he hrel
  by_contra hn
  have hcl : IsClosed {p z} := by
    have hh : closure {p z} ≠ (univ : Set B) := fun ee =>
      hn ((show IsGenericPoint (p z) univ from ee).eq (genericPoint_spec B))
    exact (finite_closed_curve (dim_curve w) isClosed_closure hh).2 (subset_closure rfl)
  let j := pointOfClosedPoint ρ (p z) hcl
  have hj : j ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id _ _ hj
  have : AlgebraicGeometry.IsIntegral (pullback p j : Scheme) := inferInstance
  have hd := dim_curve (fibre_smoothn π dim ρ w p hp j)
  have hjz : p z ∈ range (⇑j) := ⟨closedPoint K,pointOfClosedPoint_apply ..⟩
  have hh := vertical_prime_line π dim ρ w p j hd hz.1 hjz
  have hnum := fibre_intersection_degree_multiple ρ π dim w p hy (cartierLine j.ker) (canonical p)
  rw [closed_point_line_degree ρ w j,one_mul,intersection_comm π dim _ (p.lineMap (cartierLine j.ker)),
    intersection_iso_left π dim hh,intersection_prime π dim hz.1,hKF] at hnum
  exact (by decide : (0:ℤ) ≠ -2) (hz.2.symm.trans hnum)

theorem zero_canonical_self_zero {z : X} (hz : z ∈ ZeroPrime (canonical p)) :
    weight (primeLine z) z = 0 := by
  rw [← intersection_prime π dim hz.1]
  exact zero_canonical_intersection π dim ρ w p hp s hs hx hr hy i e he hrel hz hz

end DML.Ramification
