import ProductDegreeScaling
import ProductCoverDegree
import NumericFibrationExclusion
import NonPCFFibrationDML
import FibrationActualDegree

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.ProjectivePlane

attribute [local instance] Line.integral_source

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
theorem equal_product_nonpcf_no_chain {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] (w : SmoothN π 1)
    (u : X ⟶ X) [IsFinite u] [IsDominant u]
    (v : source K ⟶ source K) [IsFinite v] [IsDominant v]
    (hu : u ≫ π = π) (hv : v ≫ lineBase K = lineBase K)
    {d : ℕ} (hd : 1 < d) (hdu : coverDegree u = d) (hdv : coverDegree v = d)
    (hn : ¬ LinePCF v) {A : X.Line} (ha : A.IsAmple) :
    ¬ GrowingPrimeChain (pullback.fst π (lineBase K) ≫ π)
      (productMap π (lineBase K) u v hu hv)
      ((pullback.fst π (lineBase K)).lineMap A * (pullback.snd π (lineBase K)).lineMap (lineBundle K)) := by
  classical
  let ρ := lineBase K
  let p := pullback.snd π ρ
  let q := pullback.fst π ρ
  let τ := q ≫ π
  let F := productMap π ρ u v hu hv
  let H := q.lineMap A * p.lineMap (lineBundle K)
  have w' := Line.source_smooth K
  have := w.smooth
  have : Smooth ρ := w'.smooth
  have : IsProjective ρ := inferInstanceAs (IsProjective (lineBase K))
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have := LocallyOfFiniteType.isLocallyNoetherian ρ
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : GeometricallyIntegral π := geom_integral_of_closed π
  have : GeometricallyIntegral ρ := geom_integral_of_closed ρ
  have : AlgebraicGeometry.IsIntegral (pullback π ρ : Scheme) := inferInstance
  have : IsProjective q := IsProjective.of_isPullback (IsPullback.of_hasPullback π ρ).flip inferInstance
  have : IsProjective p := IsProjective.of_isPullback (IsPullback.of_hasPullback π ρ) inferInstance
  have : Smooth q := MorphismProperty.of_isPullback (IsPullback.of_hasPullback π ρ).flip inferInstance
  have : Smooth p := MorphismProperty.of_isPullback (IsPullback.of_hasPullback π ρ) inferInstance
  have : GeometricallyIntegral p := inferInstanceAs (GeometricallyIntegral (pullback.snd π ρ))
  have : IsProjective τ := inferInstance
  have : Smooth τ := inferInstance
  have ht : SmoothN τ 2 := ⟨inferInstance,fun z => by
    dsimp [τ]
    rw [Scheme.Hom.rdim_comp,w.rdim,
      Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback π ρ).flip,w'.rdim]⟩
  have dim := dim_surface ht
  have := IsProjective.isProper τ
  have := LocallyOfFiniteType.isLocallyNoetherian τ
  have := sep_of_sep τ
  have hF₁ : F ≫ q = q ≫ u := by dsimp [F,q,productMap]; rw [Category.assoc,right_fst,left_fst]
  have hF₂ : F ≫ p = p ≫ v := by
    dsimp [F,p,productMap]; rw [Category.assoc,right_snd,← Category.assoc,left_snd]
  have hF : F ≫ τ = τ := by rw [← Category.assoc,hF₁,Category.assoc,hu]
  have hpt : p ≫ ρ = τ := pullback.condition.symm
  have : Flat u := flat_curve_target w u
  have : Flat v := flat_curve_target w' v
  have : LocallyOfFinitePresentation u := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation v := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsFinite (leftMap π ρ u hu) := MorphismProperty.of_isPullback (left_square ..).flip inferInstance
  have : IsFinite (rightMap π ρ v hv) := MorphismProperty.of_isPullback (right_square ..).flip inferInstance
  have : IsFinite F := inferInstanceAs (IsFinite (leftMap π ρ u hu ≫ rightMap π ρ v hv))
  obtain ⟨_,hprod⟩ := product_cover_degree π ρ u v hu hv
  change coverDegree F = _ at hprod
  have : AlgebraicGeometry.IsIntegral (pullback p v : Scheme) := inferInstance
  let G := fibrationLift p F v hF₂
  have : IsFinite G := fibrationLift_finite p F v hF₂
  have : Flat G := fibrationLift_flat τ dim ρ w' p hpt F v hF₂
  have : AlgebraicGeometry.Surjective G := fibration_lift_surjective τ dim ρ w' p hpt F v hF₂
  have : IsDominant G := ⟨G.surjective.denseRange⟩
  have : IsProjective (pullback.snd p v) := IsProjective.of_isPullback (.of_hasPullback ..) inferInstance
  have := IsProjective.isProper (pullback.snd p v)
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p v ≫ ρ)
  have : LocallyOfFinitePresentation G := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hG := actual_degree_product τ dim ρ w' p hpt F v hF₂
  change coverDegree F = coverDegree G * coverDegree v at hG
  rw [hprod,hdu,hdv] at hG
  have hdegree : coverDegree G = d := by nlinarith
  have hdeg (x : (pullback π ρ : Scheme)) (_ : IsClosed {x}) :
      G.finrank (G x) ≤ d := (rank_eq_degree G _).trans hdegree |>.le
  have hb : (lineBundle K).IsAmple := direction_ample K
  have hH : H.IsAmple := product_ample π ρ ha hb
  have hpolar := p1_polarized_of_degree v hv hdv
  let l := Classical.choose (exists_line_avoiding (genericPoint (space K)))
  obtain ⟨m,hm⟩ := weight_bounded_of_same_cut τ H (p.lineMap (l.incl.lineMap (hyperplane K))) hH
    {x | Order.height x = 1 ∧ IsClosed {p x}} (fun _ h => h.1)
    (fun x h => p1_vertical_cut τ dim p hpt l x h.1 h.2)
  rintro ⟨y,hy,hi,hs,hl,hgrow⟩
  let e (i : ℕ) := (CurveModel.exists_model τ (y i) (hy i)).some
  choose a hfin hdom hcomm using fun i => (e (i+1)).next (e i) F (hs i)
  let c : NormalizedChain τ F := ⟨y,hy,hi,e,a,hcomm⟩
  have hscale (i : ℕ) : degree ((c.ν i).lineMap (F.lineMap H)) = d * c.deg H i :=
    product_line_degree_scaling π ρ w w' u v hu hv hdu hdv (c.base i) (c.curves i).smooth
      (c.ν i) rfl A (lineBundle K)
  exact fibration_exclude_numeric (c := c) p hpt hv hF₂ hF hH hd hscale hpolar hn
    ⟨m,fun x hx hx' => hm x ⟨hx,hx'⟩⟩ hdeg
    (fun i => (e i).low (hl i)) hgrow

end DML.Product
