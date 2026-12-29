module

public import PlanePicard

/-! The Picard multiplier of a dominant endomorphism is positive.
Test the class on a prime of the geometric plane. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.Picard

variable {K : Type} [Field K] [CharZero K] (f : space K ⟶ space K)
    (hf : f ≫ base K = base K) [IsDominant f]

include hf in
theorem positive_degree :
    ∃ d : ℕ, 0 < d ∧ ∀ L : (space K).Line, (f.lineMap L).Isomorphic (L^d) := by
  have := geometric K
  have := projective_finite (base K) (surface K).le f hf
  obtain ⟨n,hn⟩ := multiplier K f
  let j := geomProj (base K)
  let q := geomπ (base K)
  have sq : IsPullback j q (base K) (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  let e := geometricIso K
  obtain ⟨x,hx,_⟩ := planeChart_boundary (AlgebraicClosure K) 0
  let y := e.inv x
  have hy : Order.height y = 1 := (e.inv.height_of_isClosedImmersion x).trans hx
  have he : numClass (j.lineMap (f.lineMap (hyperplane K))) =
      n • numClass (j.lineMap (hyperplane K)) := by
    rw [numClass_congr q ((hn _).pull j),map_zpow,numClass_zpow q]
  have ht := degree_eq_mul (locus_dim y hy) (numClass_restrict (incl y) he)
  have h' : 0 < n := by
    have h₁ := weight_pos y q hy (((ample K).pull_affine f).pull_affine j)
    have h₂ := weight_pos y q hy ((ample K).pull_affine j)
    unfold weight at h₁ h₂
    exact pos_of_mul_pos_left (h₁.trans_eq ht) h₂.le
  refine ⟨n.toNat,by omega,fun L => ?_⟩
  have hh := hn L
  rwa [← Int.toNat_of_nonneg h'.le,zpow_natCast] at hh

end DML.ProjectivePlane
