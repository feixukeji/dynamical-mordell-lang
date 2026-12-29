import FibrationSeparation
import FibrationLiftRank
import DirectionDegree
import VerticalWeight

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K)
    [IsProjective π] [Smooth π] (dim : topologicalKrullDim X = 2)
    {f : X ⟶ X} [IsFinite f] [IsDominant f] (hf : f ≫ π = π)
    {b : source K ⟶ source K} (p : X ⟶ source K) [Smooth p]
    (ho : p ≫ lineBase K = π) (hb : b ≫ lineBase K = lineBase K)
    (hc : f ≫ p = p ≫ b)
    [PreconnectedSpace (pullback p b : Scheme)]
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hpolar : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))

include dim hf ho hb hc ha hd hp hpolar

theorem smooth_fibration_exclude (c : NormalizedChain π f)
    (hn : ¬ LinePCF b)
    (hbound : ∃ B : ℤ, ∀ x : X, Order.height x = 1 → IsClosed {p x} → weight H x ≤ B)
    (hk : LowCanonical c) :
    ¬ Tendsto (fun i => weight H (c.x i)) atTop atTop := by
  have := Line.integral_source K
  have : IsProjective (lineBase K) := inferInstanceAs (IsProjective (ProjectiveLine.π (Sp K)))
  have := IsProjective.isProper (lineBase K)
  have := IsProjective.isProper π
  have := sep_of_sep π
  have hsm := Line.source_smooth K
  have := hsm.smooth
  have he : degree (b.lineMap (lineBundle K)) = (d : ℤ) := by
    rw [degree_congr (lineBase K) (Line.source_dim K) hpolar,
      DML.Numeric.power_degree (lineBase K) (Line.source_dim K)]
    rw [lineBundle,degree_relO1_line,mul_one]
  obtain ⟨_,_,hdeg⟩ := direction_degree b hb d (by omega) he
  have : Flat b := b.flat_of_smooth_lqf (lineBase K) (lineBase K)
    (fun z => by rw [hsm.rdim,hsm.rdim])
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase K)
  have : LocallyOfFinitePresentation b :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hdim := rank_two π dim
  have : Flat f := f.flat_of_smooth_lqf π π (fun z => by rw [hdim.rdim,hdim.rdim])
  have := fibrationLift_flat π dim (lineBase K) hsm p ho f b hc
  have hu := fibration_lift_rank_of_degree π dim ha f hf p b hc hd hp hdeg
  exact fibration_exclude_normalized p ho hb hc (c := c) hf ha hd hp hpolar hn hbound
    (fun z _ => hu z) hk

include dim hf ho hb hc ha hd hp hpolar

theorem cut_fibration_exclude (c : NormalizedChain π f)
    (hn : ¬ LinePCF b) {B : X.Line}
    (hcut : ∀ x : X, Order.height x = 1 → IsClosed {p x} →
      ∃ s : X.Raw, Cut (incl x) B s)
    (hk : LowCanonical c) :
    ¬ Tendsto (fun i => weight H (c.x i)) atTop atTop := by
  obtain ⟨m,hm⟩ := weight_bounded_of_same_cut π H B ha
    {x | Order.height x = 1 ∧ IsClosed {p x}} (fun _ h => h.1)
    (fun x h => hcut x h.1 h.2)
  exact smooth_fibration_exclude π dim hf p ho hb hc ha hd hp hpolar c hn
    ⟨m,fun x hx hs => hm x ⟨hx,hs⟩⟩ hk

end DML.ProjectivePlane
