import RelativeGenericPicard

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem relative_picard_of_generic_generator {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (hρ : SmoothN ρ 1)
    (p : X ⟶ B) [Smooth p] [IsProjective p] [IsDominant p] [GeometricallyIntegral p]
    (hp : p ≫ ρ = π)
    [AlgebraicGeometry.IsIntegral (pullback p (B.fromSpecStalk (genericPoint B)) : Scheme)]
    (x : X)
    (hgen : ∀ L : X.Line, ∃ m : ℤ,
      ((pullback.fst p (B.fromSpecStalk (genericPoint B))).lineMap L).Isomorphic
        (((pullback.fst p (B.fromSpecStalk (genericPoint B))).lineMap (primeLine x))^m))
    (L : X.Line) : ∃ (N : B.Line) (m : ℤ),
      ((primeLine x)^m * p.lineMap N).Isomorphic L := by
  classical
  obtain ⟨m,hm⟩ := hgen L
  let j := pullback.fst p (B.fromSpecStalk (genericPoint B))
  let D := L * ((primeLine x)^m)⁻¹
  have hd : (j.lineMap D).Isomorphic 1 := by
    dsimp [D]
    rw [map_mul, map_inv, map_zpow]
    exact (hm.mul (Isomorphic.refl _)).trans (by rw [mul_inv_cancel])
  obtain ⟨N,hN⟩ := relative_picard_generic_trivial π dim ρ hρ p hp D hd
  refine ⟨N,m,?_⟩
  have h : ((primeLine x)^m * p.lineMap N).Isomorphic ((primeLine x)^m * D) :=
    (Isomorphic.refl _).mul hN
  apply h.trans
  dsimp [D]
  rw [← mul_assoc, mul_comm ((primeLine x)^m) L, mul_assoc, mul_inv_cancel, mul_one]

end DML.Picard
