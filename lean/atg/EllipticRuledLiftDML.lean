import EllipticRuledCoverMap
import EllipticProductCoverDegrees
import ProductMapSplit
import EtaleP1ProductAll

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Product DML.ProjectivePlane
attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem elliptic_ruled_dml_of_lift {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B D : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    [AlgebraicGeometry.IsIntegral D]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    (ρ : B ⟶ Sp K) [IsProjective ρ] (w : SmoothN ρ 1) (hcan : degree (canonical ρ) = 0)
    (p : X ⟶ B) [IsProjective p] [Smooth p] [GeometricallyIntegral p] (hp : p ≫ ρ = π)
    (a : D ⟶ B) [IsFinite a] [IsDominant a] [Etale a] [IsProjective (a ≫ ρ)]
    (wa : SmoothN (a ≫ ρ) 1)
    (E : (pullback p a : Scheme) ≅ (pullback (a ≫ ρ) (lineBase K) : Scheme))
    (hE : E.hom ≫ pullback.fst (a ≫ ρ) (lineBase K) = pullback.snd p a)
    (f : X ⟶ X) [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    (g : B ⟶ B) [IsFinite g] [IsDominant g] (hg : g ≫ ρ = ρ) (hc : f ≫ p = p ≫ g)
    (G : D ⟶ D) (hG : G ≫ a = a ≫ g) : DML.FieldDML π f hf := by
  let δ := a ≫ ρ
  have hGδ : G ≫ δ = δ := by rw [← Category.assoc,hG,Category.assoc,hg]
  have : IsFinite (G ≫ a) := hG.symm ▸ inferInstanceAs (IsFinite (a ≫ g))
  have : IsFinite G := IsFinite.of_comp G a
  have := w.smooth
  have : Smooth δ := wa.smooth
  have : IsProjective δ := inferInstanceAs (IsProjective (a ≫ ρ))
  have := IsProjective.isProper δ
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian δ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : Flat G := G.flat_of_smooth_lqf δ δ (fun _ => by rw [wa.rdim,wa.rdim])
  have : LocallyOfFinitePresentation G := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : AlgebraicGeometry.Surjective G := finite_flat_surjective_connected G
  have : IsDominant G := ⟨G.surjective.denseRange⟩
  have hdcan := canonical_degree_etale_cover ρ w a wa
  rw [hcan,mul_zero] at hdcan
  have : Etale G := nonnegative_canonical_curve_etale δ wa G hGδ hdcan.ge
  obtain ⟨j,H,_,_,_,_,hj,hH,hH₁⟩ := ruled_trivial_cover_map π dim ρ w p hp a wa E hE f g G hG hc hg
  obtain ⟨v,hv,hH₂⟩ := product_map_split δ wa H G hGδ hH₁
  let t := pullback.snd δ (lineBase K)
  have : AlgebraicGeometry.Surjective δ := ⟨Function.surjective_to_subsingleton _⟩
  have : AlgebraicGeometry.Surjective t :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback δ (lineBase K)) inferInstance
  have : IsDominant t := ⟨t.surjective.denseRange⟩
  have : IsDominant (t ≫ v) := hH₂ ▸ inferInstanceAs (IsDominant (H ≫ t))
  have : IsDominant v := IsDominant.of_comp t v
  have : IsFinite v := dominant_curve_finite (lineBase K) (Line.source_dim K)
    (lineBase K) (Line.source_dim K) v hv
  have hprod : H = productMap δ (lineBase K) G v hGδ hv := by
    apply pullback.hom_ext
    · rw [hH₁,productMap,Category.assoc,right_fst,left_fst]
    · rw [hH₂,productMap,Category.assoc,right_snd,← Category.assoc,left_snd]
  have hh : productMap δ (lineBase K) G v hGδ hv ≫ j = j ≫ f := hprod ▸ hH
  have : GeometricallyIntegral δ := geom_integral_of_closed δ
  exact DML.FieldDML.of_surjective_semiconj π (pullback.fst δ (lineBase K) ≫ δ) j hj f _ hf
    (by dsimp [productMap]; rw [Category.assoc, ← Category.assoc (rightMap δ (lineBase K) v hv),
      right_fst, ← Category.assoc,left_fst,Category.assoc,hGδ]) hh
    (etale_p1_product_field_dml δ wa G v hGδ hv)

end DML.Ramification
