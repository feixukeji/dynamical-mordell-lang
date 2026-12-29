import DirectCandidate
import FiniteCurveProjection
import ProductCriticalMap

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

theorem section_orbit_over {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)
    (x : X.pt K) (hx : x.hom ≫ π = 𝟙 _) (n : ℕ) :
    ((((f.pt)^[n]) x).hom ≫ π) = 𝟙 _ := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    change ((((f.pt)^[n]) x).hom ≫ f) ≫ π = _
    rw [Category.assoc,hf,ih]

theorem section_orbit_support_injective {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) (f : X ⟶ X) (hf : f ≫ π = π)
    (x : X.pt K) (hx : x.hom ≫ π = 𝟙 _)
    (hi : Function.Injective (fun n : ℕ => (f.pt^[n]) x)) :
    Function.Injective (fun n : ℕ => (((f.pt)^[n]) x).support) := by
  intro m n he
  apply hi
  apply Scheme.pt.ext
  exact DML.equal_on_sections π _ _ (section_orbit_over π f hf x hx m)
    (section_orbit_over π f hf x hx n) (IsLocalRing.closedPoint K) he

set_option backward.isDefEq.respectTransparency false in
theorem dominant_of_frequent_hits {K : Type} [Field K]
    {X Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] (hd : topologicalKrullDim X = 1)
    (p : Z ⟶ X) (x : ℕ → X) (hi : Function.Injective x)
    (hh : ∃ᶠ n in atTop, x n ∈ range (⇑p)) : IsDominant p := by
  classical
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  by_contra hn
  have hne : closure (range (⇑p)) ≠ univ := fun he => hn
    ((isDominant_iff p).mpr (dense_iff_closure_eq.mpr he))
  have hfin := (OAI.NumberTheory.Transcendence.MixedTate.finite_closed_curve hd isClosed_closure hne).1
  have he : ∀ᶠ n in atTop, x n ∉ range (⇑p) :=
    (avoids_finite hi hfin).mono fun n hn hp => hn (subset_closure hp)
  exact (Filter.not_frequently.mpr he) hh

end DML.Product
