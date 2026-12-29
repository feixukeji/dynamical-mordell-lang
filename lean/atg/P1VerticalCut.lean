import SmoothFibreData
import SmoothFibrationExclusion

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.ProjectivePlane

set_option backward.isDefEq.respectTransparency false in
theorem cut_from_closed_point {X : Scheme.{0}} (y : X) (hy : IsClosed {y})
    {L : X.Line} {s : X.Raw} (hs : Cut (incl y) L s) :
    Cut (X.fromSpecResidueField y) L s := by
  classical
  have : IsClosedImmersion (X.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have hr : range (X.fromSpecResidueField y) = range (incl y) := by
    rw [Scheme.range_fromSpecResidueField, locus_range, hy.closure_eq]
  obtain ⟨u,hu,he⟩ := presentation_iso hr
  have := hu
  have sq : IsPullback u (X.fromSpecResidueField y) (incl y) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using he⟩
  have hk : (X.fromSpecResidueField y).ker = (incl y).ker := by
    simpa using ker_of_closed_pullback sq.flip
  exact ⟨⟨hs.toCuts.reg, fun z => by rw [hk]; exact hs.toCuts.stalk z⟩, hs.regular⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem p1_vertical_cut {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [Smooth π] (dim : topologicalKrullDim X = 2)
    (p : X ⟶ source K) [Smooth p] [GeometricallyIntegral p]
    (ho : p ≫ lineBase K = π) (l : Line K)
    (x : X) (hx : Order.height x = 1) (hpx : IsClosed {p x}) :
    ∃ s : X.Raw, Cut (incl x) (p.lineMap (l.incl.lineMap (hyperplane K))) s := by
  classical
  have := Line.integral_source K
  have : IsDominant p := by
    have hs : Function.Surjective (⇑p) := by
      intro y
      have sq : IsPullback (p.fiberι y) (p.fiberToSpecResidueField y)
          p ((source K).fromSpecResidueField y) := .of_hasPullback ..
      have := GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
      have hz := (p.range_fiberι y).le ⟨genericPoint (p.fiber y),rfl⟩
      exact ⟨_,hz⟩
    exact ⟨hs.denseRange⟩
  obtain ⟨t,ht⟩ := line_point_cut l (p x) hpx
  have : IsClosedImmersion ((source K).fromSpecResidueField (p x)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hpx
  have ht' := cut_from_closed_point (p x) hpx ht
  let sq : IsPullback (p.fiberι (p x)) (p.fiberToSpecResidueField (p x))
      p ((source K).fromSpecResidueField (p x)) := .of_hasPullback ..
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
  have hd := fibre_dimension π dim (lineBase K) (Line.source_smooth K) p ho (p x)
  have hr : x ∈ range (p.fiberι (p x)) := by rw [p.range_fiberι]; rfl
  exact ⟨p.rawMap t, vertical_cut_of_pullback π p _ _ _ sq ht' hd hx hr⟩

end DML.Ramification

namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem p1_fibration_exclude {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {f : X ⟶ X} [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {b : source K ⟶ source K} (p : X ⟶ source K) [Smooth p] [GeometricallyIntegral p]
    (ho : p ≫ lineBase K = π) (hb : b ≫ lineBase K = lineBase K)
    (hc : f ≫ p = p ≫ b) {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hpolar : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))
    (c : NormalizedChain π f) (hn : ¬ LinePCF b) (hk : LowCanonical c) :
    ¬ Tendsto (fun i => weight H (c.x i)) atTop atTop := by
  classical
  have := Line.integral_source K
  have : ConnectedSpace (source K) := inferInstance
  have : GeometricallyConnected p := by
    constructor
    intro F _ e Z j q sq
    have := GeometricallyIntegral.geometrically_isIntegral e j q sq
    exact IrreducibleSpace.connectedSpace _
  have : GeometricallyConnected (pullback.snd p b) := inferInstance
  have : Smooth (pullback.snd p b) := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback p b) (inferInstance : Smooth p)
  have : ConnectedSpace (pullback p b : Scheme) :=
    GeometricallyConnected.connectedSpace (pullback.snd p b) (Scheme.Hom.isOpenMap _)
  let l := Classical.choose (exists_line_avoiding (genericPoint (space K)))
  exact cut_fibration_exclude π dim hf p ho hb hc ha hd hp hpolar c hn
    (fun x hx hpx => p1_vertical_cut π dim p ho l x hx hpx) hk

end DML.ProjectivePlane
