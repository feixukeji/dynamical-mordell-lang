import PrimeSectionAdjunction
import RelativeCanonicalNumerics

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem section_weight_restrict {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (ρ : B ⟶ Sp K) [IsProjective ρ]
    (db : topologicalKrullDim B = 1) (s : B ⟶ X) [IsClosedImmersion s]
    (hsπ : s ≫ π = ρ)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x}) (L : X.Line) :
    weight L x = degree (s.lineMap L) := by
  classical
  obtain ⟨u,hu,he⟩ := presentation_iso (hr.trans (locus_range x).symm)
  have := hu
  have : IsProjective (incl x ≫ π) := by
    have := IsProjective.of_isClosedImmersion (incl x)
    exact IsProjective.comp _ _
  have hdg : coverDegree u = 1 := by
    rw [← rank_eq_degree u (genericPoint _), u.finrank_eq_one_of_isIso]
    rfl
  have hh := flat_projection (incl x ≫ π) (locus_dim x hx) ρ db u
    (by rw [← Category.assoc, he, hsπ]) ((incl x).lineMap L)
  rw [hdg, Nat.cast_one, one_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    he] at hh
  exact hh.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_canonical_section_intersection {K : Type} [Field K] [IsAlgClosed K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) (hp : SmoothN p 1) (hpbase : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s]
    (hs : s ≫ p = 𝟙 B) {x : X} (hx : Order.height x = 1)
    (hr : range (⇑s) = closure {x}) :
    intersection π dim (canonical p) (primeLine x) =
      - intersection π dim (primeLine x) (primeLine x) := by
  have hi := prime_section_adjunction π (rank_two π dim) p hp s hs hx hr
  have he := degree_congr ρ (dim_curve hρ) hi
  have h1 : degree (1 : B.Line) = 0 := by
    have hh := degree_mul ρ (dim_curve hρ) (1 : B.Line) 1
    rw [one_mul] at hh
    omega
  rw [h1] at he
  rw [intersection_comm π dim (canonical p) (primeLine x), intersection_prime π dim hx,
    intersection_prime π dim hx]
  have hsπ : s ≫ π = ρ := by rw [← hpbase, ← Category.assoc, hs, Category.id_comp]
  have hw := section_weight_restrict π ρ (dim_curve hρ) s hsπ hx hr
    (canonical p * primeLine x)
  rw [weight_mul_prime π hx, he] at hw
  omega

end DML.Ramification
