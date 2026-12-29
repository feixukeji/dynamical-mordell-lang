import FibrationLocalDegree
import NumericFinitePull

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fibration_lift_rank {K : Type} [Field K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K)
    [IsProjective π] (dim : topologicalKrullDim X = 2) {H : X.Line}
    (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f] (hf : f ≫ π = π)
    (p : X ⟶ B) (g : B ⟶ B) [IsFinite g] [Flat g]
    (hfg : f ≫ p = p ≫ g) {d : ℕ} (hd : 1 < d)
    (hH : H.IsAmple) (hpol : (f.lineMap H).Isomorphic (H^d))
    (hg : ∀ b : B, g.finrank b = d)
    [PreconnectedSpace (pullback p g : Scheme)]
    [Flat (fibrationLift p f g hfg)] :
    ∀ x : X, (fibrationLift p f g hfg).finrank (fibrationLift p f g hfg x) ≤ d := by
  classical
  let w := fibrationLift p f g hfg
  let a := pullback.fst p g
  have ha : IsPullback (pullback.fst p g) (pullback.snd p g) p g :=
    .of_hasPullback ..
  have : IsFinite a := MorphismProperty.of_isPullback ha.flip (inferInstance : IsFinite g)
  have : Flat a := MorphismProperty.of_isPullback ha.flip (inferInstance : Flat g)
  have : IsFinite w := fibrationLift_finite p f g hfg
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : LocallyOfFiniteType π := inferInstance
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have ht : LocallyOfFiniteType (a ≫ π) := inferInstance
  have : IsLocallyNoetherian (pullback p g : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian (a ≫ π)
  have : LocallyOfFinitePresentation w :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hdeg := polarized_rank π dim f hf hH hd hpol
  intro x
  have hc (t : (pullback p g : Scheme)) : w.finrank t = w.finrank (w x) :=
    w.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace t (w x)
  have hh := Scheme.Hom.finrank_comp w a (f x) (fun t _ => hc t)
  have hwa : w ≫ a = f := fibrationLift_fst ..
  rw [hwa] at hh
  have hfa : a.finrank (f x) = d := by
    change (pullback.fst p g).finrank (f x) = d
    rw [Scheme.Hom.finrank_pullback_fst, hg]
  rw [hfa, rank_eq_degree f (f x)] at hh
  have : d * w.finrank (w x) ≤ d^2 := hh.symm.le.trans hdeg
  change w.finrank (w x) ≤ d
  nlinarith

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fibrationLift_flat {K : Type} [Field K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) (hρ : SmoothN ρ 1) (p : X ⟶ B) [Smooth p] (hp : p ≫ ρ = π)
    (f : X ⟶ X) [IsFinite f] (g : B ⟶ B) [IsFinite g]
    (hf : f ≫ p = p ≫ g) : Flat (fibrationLift p f g hf) := by
  have := hρ.smooth
  let a := pullback.fst p g
  let b := pullback.snd p g
  let w := fibrationLift p f g hf
  have ha : IsPullback a b p g := .of_hasPullback ..
  have : Smooth b := MorphismProperty.of_isPullback ha (inferInstance : Smooth p)
  have : Smooth (b ≫ ρ) := inferInstance
  have : IsFinite w := fibrationLift_finite p f g hf
  have : LocallyQuasiFinite w := inferInstance
  have hdim (x : X) : π.rdim x = 2 := (rank_two π dim).rdim x
  have hpdim (x : X) : p.rdim x = 1 := by
    have hh := Scheme.Hom.rdim_comp p ρ x
    rw [hp, hdim, hρ.rdim] at hh
    omega
  have hbdim (t : (pullback p g : Scheme)) : (b ≫ ρ).rdim t = 2 := by
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_baseChange ha, hpdim, hρ.rdim]
  apply w.flat_of_smooth_lqf π (b ≫ ρ)
  intro x
  rw [hbdim, hdim]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fibration_lift_rank_of_degree {K : Type} [Field K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] (dim : topologicalKrullDim X = 2)
    {H : X.Line} (hH : H.IsAmple)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] [Flat f] (hf : f ≫ π = π)
    (p : X ⟶ B) (g : B ⟶ B) [IsFinite g] [IsDominant g] [Flat g]
    [LocallyOfFinitePresentation g] (hfg : f ≫ p = p ≫ g)
    {d : ℕ} (hd : 1 < d) (hpol : (f.lineMap H).Isomorphic (H^d))
    (hg : coverDegree g = d) [PreconnectedSpace (pullback p g : Scheme)]
    [Flat (fibrationLift p f g hfg)] :
    ∀ x : X, (fibrationLift p f g hfg).finrank (fibrationLift p f g hfg x) ≤ d := by
  have : ∀ b : B, g.finrank b = d := fun b => (rank_eq_degree g b).trans hg
  exact fibration_lift_rank π dim f hf p g hfg hd hH hpol this

end DML.Ramification
