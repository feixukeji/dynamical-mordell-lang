import ZeroCanonicalHorizontal
import DominantMapFromCurve

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsDominant p] [Smooth p] [IsProjective p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)

include dim w hp

omit [CharZero K] [IsProjective p] in
theorem negative_prime_horizontal {z : X} (hz : Order.height z = 1)
    (hn : weight (primeLine z) z < 0) : p z = genericPoint B := by
  classical
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.jacobsonSpace ρ
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType ρ
  by_contra hne
  have hcl : IsClosed {p z} := by
    have hh : closure {p z} ≠ (univ : Set B) := fun ee =>
      hne ((show IsGenericPoint (p z) univ from ee).eq (genericPoint_spec B))
    exact (finite_closed_curve (dim_curve w) isClosed_closure hh).2 (subset_closure rfl)
  let j := pointOfClosedPoint ρ (p z) hcl
  have hj : j ≫ ρ = 𝟙 _ := pointOfClosedPoint_comp ..
  have : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id _ _ hj
  have : AlgebraicGeometry.IsIntegral (pullback p j : Scheme) := inferInstance
  have hd := dim_curve (fibre_smoothn π dim ρ w p hp j)
  have hjz : p z ∈ range (⇑j) := ⟨closedPoint K,pointOfClosedPoint_apply ..⟩
  have hh := vertical_prime_line π dim ρ w p j hd hz hjz
  have hw := vertical_weight_zero π ρ p hz (p z) (vertical_constant p hcl rfl) (cartierLine j.ker)
  rw [weight_congr_prime π hz hh] at hw
  exact hn.ne hw

omit dim [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X] [Smooth π] [IsDominant p] [Smooth p] [IsProjective p] [GeometricallyIntegral p] [CharZero K] in
theorem horizontal_prime_finite {z : X} (hz : Order.height z = 1) (hgen : p z = genericPoint B) :
    IsDominant (incl z ≫ p) ∧ IsFinite (incl z ≫ p) := by
  have : IsDominant (incl z ≫ p) :=
    ⟨fun b => (genericPoint_specializes b).mem_closed isClosed_closure
      (subset_closure ⟨genericPoint (locus z),by rw [Scheme.Hom.comp_apply,locus_generic,hgen]⟩)⟩
  have := IsProjective.of_isClosedImmersion (incl z)
  have := IsProjective.comp (incl z) π
  exact ⟨inferInstance,dominant_curve_finite (incl z ≫ π) (locus_dim z hz) ρ
    (dim_curve w) (incl z ≫ p) (by rw [Category.assoc,hp])⟩

end DML.Ramification
