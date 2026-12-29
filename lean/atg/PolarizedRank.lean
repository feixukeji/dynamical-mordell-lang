module

public import QuadraticSections

/-! Generic degree of a polarized finite self-map of an integral surface.
Only the upper bound is needed to control the local degree of a cycle. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

theorem function_basis (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    ∃ v : Fin (coverDegree f) → X.Fn,
      ∀ c : Fin (coverDegree f) → Y.Fn, ∑ i, v i * f.mapFn (c i) = 0 → ∀ i, c i = 0 := by
  let _ := f.mapFn.toAlgebra
  have hf : IsFinite (Sp.map f.mapFn) :=
    MorphismProperty.of_isPullback (generic_square f) (inferInstance : IsFinite f)
  have : Module.Finite Y.Fn X.Fn := (IsFinite.SpecMap_iff _).mp hf
  let v := Module.finBasis Y.Fn X.Fn
  refine ⟨v,fun c hc => Fintype.linearIndependent_iff.mp v.linearIndependent c ?_⟩
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hc
  rw [Algebra.smul_def,mul_comm]; rfl

theorem polarized_rank {K : Type} [Field K] [CharZero K]
    (π : X ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim X = 2)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d)) : coverDegree f ≤ d^2 := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have : IsProjective (f ≫ π) := by rw [hf]; infer_instance
  obtain ⟨v,hv⟩ := function_basis f
  obtain ⟨m,s,_,hs,ht⟩ := (ha.big.eventually_ratios 1 (finite_range v)).exists
  obtain ⟨C,hC⟩ := quadratic_sections π dim H
  refine top_rate (fun n => Numerical.hd π (H^n)) _ _ m C hd ?_ ?_ hC
  · rw [pow_zero]
    exact (eff_iff_hd π).mp eff_one
  intro n
  have h := section_growth π f (M := H^m * 1) v hv s hs (fun i => ht _ (mem_range_self _)) (H^n)
  rw [hf,mul_one,map_pow,hd_congr π ((LineBundle.Isomorphic.refl _).mul (hp.pow n)),
    ← pow_mul,← pow_add] at h
  exact h

end DML.Ramification
