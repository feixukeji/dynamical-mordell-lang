import UnequalProductRational
import UnequalDegreeRationalOrbit
noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order Filter TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem unequal_degree_product_rational {K : Type} [Field K] [CharZero K]
    (fg : (⊤ : IntermediateField ℚ K).FG) {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K) [IsProjective π] [IsProjective ρ]
    [Smooth π] [Smooth ρ] [GeometricallyIntegral π] [GeometricallyIntegral ρ]
    (w₁ : SmoothN π 1) (w₂ : SmoothN ρ 1)
    [AlgebraicGeometry.IsIntegral (pullback π ρ : Scheme)]
    (dt : topologicalKrullDim (pullback π ρ : Scheme) ≤ 2)
    (dx : topologicalKrullDim X = 1) (dy : topologicalKrullDim Y = 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u] (v : Y ⟶ Y) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ ρ = ρ)
    {A : X.Line} {B : Y.Line} (ha : A.IsAmple) (hb : B.IsAmple)
    (hab : coverDegree v < coverDegree u)
    (x : (pullback π ρ : Scheme).pt K) (hx : x.hom ≫ (pullback.fst π ρ ≫ π) = 𝟙 _)
    (W : Set (pullback π ρ : Scheme)) (hW : IsClosed W) :
    DML.Visits (productMap π ρ u v hu hv) x.support W := by
  classical
  let F := productMap π ρ u v hu hv
  let p := pullback.fst π ρ
  let r := pullback.snd π ρ
  have hc : F ≫ p = p ≫ u := by
    dsimp [F,p,productMap]
    rw [Category.assoc,right_fst,left_fst]
  have hc' : F ≫ r = r ≫ v := by
    dsimp [F,r,productMap]
    rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have hsc : Function.Semiconj (Scheme.pt.support (X := (pullback π ρ : Scheme)) (A := K))
      F.pt F := fun z => Scheme.pt.support_pt F z
  by_cases hi : Function.Injective (fun n : ℕ => (u.pt^[n]) (p.pt x))
  · by_cases hj : Function.Injective (fun n : ℕ => (v.pt^[n]) (r.pt x))
    · have hτ : IsProjective (p ≫ π) := inferInstance
      exact unequal_degree_rational_orbit fg (p ≫ π) dt π w₁ ρ w₂ p r rfl pullback.condition.symm
        F u v hc hc' hu hv ha hb hab x hx hi hj W hW
    · obtain ⟨m,d,hd,he⟩ := periodic_shift_of_not_injective v.pt (r.pt x) hj
      let y := (F.pt^[m]) x
      have hy : y.hom ≫ (p ≫ π) = 𝟙 _ := by
        exact section_orbit_over (p ≫ π) F (by
          rw [← Category.assoc,hc,Category.assoc,hu]) x hx m
      have he' : (v.pt^[d]) (r.pt y) = r.pt y := by
        dsimp [y]
        rw [section_projection_iterate r F v hc']
        exact he
      have hh := product_visits_periodic_right π ρ dx F u v hc hc' hu hv y hy hd he' W hW
      apply DML.Visits.of_shift m
      rwa [← hsc.iterate_right m x]
  · obtain ⟨m,d,hd,he⟩ := periodic_shift_of_not_injective u.pt (p.pt x) hi
    let y := (F.pt^[m]) x
    have hy : y.hom ≫ (p ≫ π) = 𝟙 _ := by
      exact section_orbit_over (p ≫ π) F (by
        rw [← Category.assoc,hc,Category.assoc,hu]) x hx m
    have he' : (u.pt^[d]) (p.pt y) = p.pt y := by
      dsimp [y]
      rw [section_projection_iterate p F u hc]
      exact he
    have hh := product_visits_periodic_left π ρ dy F u v hc hc' hu hv y hy hd he' W hW
    apply DML.Visits.of_shift m
    rwa [← hsc.iterate_right m x]

end DML.Product
