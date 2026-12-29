import RelativeCanonicalFiniteDML
import FibrationExceptions
import ContractedJacobian

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Picard DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
theorem horizontal_critical_zero_canonical {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (s : B ⟶ X) [IsClosedImmersion s] (hs : s ≫ p = 𝟙 _)
    {x : X} (hx : Order.height x = 1) (hr : range (⇑s) = closure {x})
    {y : B} (hy : IsClosed {y}) (i : Sp K ⟶ B) [IsClosedImmersion i]
    (e : (pullback p i : Scheme) ≅ source K) (he : e.hom ≫ lineBase K = pullback.snd p i)
    (hrel : ∀ L : X.Line, ∃ (m : ℤ) (N : B.Line),
      ((primeLine x)^m * p.lineMap N).Isomorphic L)
    (hself : ∀ z : X, Order.height z = 1 → 0 ≤ weight (primeLine z) z)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] [IsDominant g] (hg : g ≫ ρ = ρ) (hc : f ≫ p = p ≫ g)
    {z : X} (hz : Order.height z = 1) (hhor : p z = genericPoint B) (hcrit : ¬ f.EtaleAt z) :
    weight (canonical p) z = 0 := by
  classical
  let Q := (pullback p g : Scheme)
  let j := pullback.fst p g
  let q := pullback.snd p g
  let u := fibrationLift p f g hc
  have hj : u ≫ j = f := fibrationLift_fst ..
  have hq : u ≫ q = p := fibrationLift_snd ..
  have sq : IsPullback j q p g := .of_hasPullback ..
  have : Smooth q := MorphismProperty.of_isPullback sq inferInstance
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.snd p g))
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : AlgebraicGeometry.IsIntegral Q := by
    change AlgebraicGeometry.IsIntegral (pullback p g : Scheme)
    infer_instance
  have := w.smooth
  let τ := q ≫ ρ
  have : Smooth τ := inferInstance
  have : IsProjective τ := inferInstance
  have hτ : SmoothN τ 2 := ⟨inferInstance,fun t => by
    dsimp [τ]
    rw [Scheme.Hom.rdim_comp,Scheme.Hom.rdim_baseChange sq,
      fibration_rdim π dim ρ w p hp,w.rdim]⟩
  have hu : u ≫ τ = π := by dsimp only [τ]; rw [← Category.assoc,hq,hp]
  have := fibration_lift_surjective π dim ρ w p hp f g hc
  have : IsDominant u := ⟨u.surjective.denseRange⟩
  let hπ := rank_two π dim
  have wp : SmoothN p 1 := ⟨inferInstance,fibration_rdim π dim ρ w p hp⟩
  have wq : SmoothN q 1 := ⟨inferInstance,fun t => by rw [Scheme.Hom.rdim_baseChange sq,wp.rdim]⟩
  have hcanX : (canonical π).Isomorphic (canonical p * p.lineMap (canonical ρ)) := by
    rw [← hp]
    exact canonical_comp ⟨1,wp.rdim⟩ ⟨1,w.rdim⟩
  have hcanQ : (canonical τ).Isomorphic (j.lineMap (canonical p) * q.lineMap (canonical ρ)) :=
    (canonical_comp ⟨1,wq.rdim⟩ ⟨1,w.rdim⟩).trans
      ((canonical_baseChange sq ⟨1,wp.rdim⟩).mul (Isomorphic.refl _))
  have hcanU : (u.lineMap (canonical τ)).Isomorphic
      (f.lineMap (canonical p) * p.lineMap (canonical ρ)) := by
    have hh := hcanQ.pull u
    rw [map_mul,← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,hj,
      ← MonoidHom.comp_apply,← Scheme.Hom.comp_lineMap,hq] at hh
    exact hh
  have hR : (canonical π / u.lineMap (canonical τ)).Isomorphic
      (canonical p / f.lineMap (canonical p)) := by
    have hh := hcanX.mul hcanU.inv
    change (canonical π * (u.lineMap (canonical τ))⁻¹).Isomorphic
      ((canonical p * p.lineMap (canonical ρ)) * (f.lineMap (canonical p) * p.lineMap (canonical ρ))⁻¹) at hh
    simpa only [div_eq_mul_inv] using
      (hh.trans (by
        rw [mul_inv_rev]
        have heq : (canonical p * p.lineMap (canonical ρ)) *
            ((p.lineMap (canonical ρ))⁻¹ * (f.lineMap (canonical p))⁻¹) =
            canonical p / f.lineMap (canonical p) := by
          rw [div_eq_mul_inv]
          group
        rw [heq]
        exact Isomorphic.refl _))
  obtain ⟨b,hb,hact⟩ := relative_canonical_action π dim ρ w p hp s hs hx hr hy i e he
    f hf g hg hc hrel
  obtain ⟨_,hkk,_⟩ := relative_canonical_coordinates π dim ρ w p hp s hs hx hr hy i e he hrel
  let M := (canonical p)⁻¹
  have hnef (t : X) (ht : Order.height t = 1) : 0 ≤ weight M t := by
    dsimp only [M]
    rw [← zpow_neg_one,weight_zpow_prime π ht]
    have hh := relative_canonical_nonpos π dim ρ w p hp s hs hx hr hy i e he hrel hself ht
    omega
  have hzero : intersection π dim (canonical π / u.lineMap (canonical τ)) M = 0 := by
    rw [intersection_iso_left π dim hR]
    have hh : intersection π dim (canonical p / f.lineMap (canonical p)) M =
        intersection π dim ((canonical p)^(1-b)) M := by
      rw [intersection_comm π dim _ M,intersection_comm π dim ((canonical p)^(1-b)) M]
      apply intersection_numeric π dim
      intro t ht
      rw [div_eq_mul_inv,weight_mul_prime π ht,← zpow_neg_one,
        weight_zpow_prime π ht,hact t ht,weight_zpow_prime π ht]
      ring
    rw [hh,intersection_zpow_left]
    dsimp only [M]
    rw [← zpow_neg_one,intersection_zpow, hkk]
    ring
  let J := hτ.jacobian hπ hu
  have hreg : (canonical π / u.lineMap (canonical τ)).Reg J := hτ.reg_jacobian hπ hu
  have hn : J ≠ 0 := fun h => jacobian_ne_zero hτ hπ u hu (genericPoint X) (congrFun h _)
  have hjet : j.EtaleAt (u z) := by
    apply Scheme.Hom.EtaleAt.baseChange sq.flip
    rw [← Scheme.Hom.comp_apply,hq,hhor]
    exact DML.etale_generic ρ w g hg
  have hnu : ¬ IsUnit (J z) := by
    intro hunit
    apply hcrit
    have h'u : u.EtaleAt z := etale_of_det hτ hπ u hu z hunit
    rw [← hj]
    exact h'u.comp hjet
  have hzero' := intersection_zero_effective π dim hreg hn hnef hzero hz hnu
  dsimp only [M] at hzero'
  rw [← zpow_neg_one,weight_zpow_prime π hz] at hzero'
  omega

end DML.Ramification
