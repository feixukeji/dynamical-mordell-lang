import FibrationLiftRank

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
theorem fibration_degree_mul {X B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (p : X ⟶ B) (f : X ⟶ X) [IsFinite f] [Flat f] [IsDominant f]
    [LocallyOfFinitePresentation f]
    (g : B ⟶ B) [IsFinite g] [Flat g] [IsDominant g] [LocallyOfFinitePresentation g]
    (hf : f ≫ p = p ≫ g)
    [AlgebraicGeometry.IsIntegral (pullback p g : Scheme)]
    [Flat (fibrationLift p f g hf)] [IsDominant (fibrationLift p f g hf)]
    [LocallyOfFinitePresentation (fibrationLift p f g hf)] :
    coverDegree f = coverDegree (fibrationLift p f g hf) * coverDegree g := by
  let w := fibrationLift p f g hf
  have : IsFinite w := fibrationLift_finite p f g hf
  let a := pullback.fst p g
  have ha : IsPullback a (pullback.snd p g) p g := .of_hasPullback ..
  have : IsFinite a := MorphismProperty.of_isPullback ha.flip (inferInstance : IsFinite g)
  have : Flat a := MorphismProperty.of_isPullback ha.flip (inferInstance : Flat g)
  have hwa : w ≫ a = f := fibrationLift_fst ..
  let x := genericPoint X
  have hh := Scheme.Hom.finrank_comp w a (f x)
    (fun t _ => rank_eq_degree w t)
  rw [hwa, rank_eq_degree f (f x)] at hh
  have hfa : a.finrank (f x) = coverDegree g := by
    change (pullback.fst p g).finrank (f x) = _
    rw [Scheme.Hom.finrank_pullback_fst, rank_eq_degree]
  rw [hfa] at hh
  exact hh.trans (Nat.mul_comm ..)

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fibration_lift_degree_le {K : Type} [Field K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsAmple)
    (f : X ⟶ X) [IsFinite f] [Flat f] [IsDominant f] [LocallyOfFinitePresentation f]
    (hf : f ≫ π = π) (p : X ⟶ B)
    (g : B ⟶ B) [IsFinite g] [Flat g] [IsDominant g] [LocallyOfFinitePresentation g]
    (hfg : f ≫ p = p ≫ g) {d : ℕ} (hd : 1 < d)
    (hpol : (f.lineMap H).Isomorphic (H^d)) (hg : coverDegree g = d)
    [AlgebraicGeometry.IsIntegral (pullback p g : Scheme)]
    [Flat (fibrationLift p f g hfg)] [IsDominant (fibrationLift p f g hfg)]
    [LocallyOfFinitePresentation (fibrationLift p f g hfg)] :
    coverDegree (fibrationLift p f g hfg) ≤ d := by
  have he := fibration_degree_mul p f g hfg
  rw [hg] at he
  have hh := polarized_rank π dim f hf hH hd hpol
  rw [he] at hh
  nlinarith

end DML.Ramification
