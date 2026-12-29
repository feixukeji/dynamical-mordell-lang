import NumericChainRelation
import FibrationSeparation
import P1VerticalCut

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X} {c : NormalizedChain π f}
    {b : source K ⟶ source K}

namespace BaseTrace
variable (a : BaseTrace c b) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hb : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))
    (hrel : ∀ i, (coverDegree (c.step i) : ℤ) * c.deg H i = d * c.deg H (i+1))

include hf ha hd hb hrel

theorem exclude_of_relation [X.IsSeparated] [IsDominant b] (ho : b ≫ lineBase K = lineBase K)
    (hn : ¬ LinePCF b) (hk : LowCanonical c) (hs : ∀ᶠ i in atTop, a.Separates d i) :
    ¬ Tendsto (c.deg H) atTop atTop := by
  intro hg
  obtain ⟨l,hl⟩ := (nonpcf_pair_bound b ho hd hb hn).exists
  have ht := a.grows_of_relation hf (by omega : 0 < d) hb hrel ha hg
  let E := 4 * (↑(d+1 : ℕ) : ℤ) * (d:ℤ)^(l+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp a.horizontal
  obtain ⟨i,hi,hse,hNi,hgt⟩ := ((c.step_large_of_relation ha (by omega : 0 < d) hrel hg).and_eventually
    (hs.and ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop E))))).exists
  obtain ⟨_,_⟩ := hN i hNi
  obtain ⟨_,_⟩ := hN (i+1+l) (by omega)
  exact hgt.not_ge (a.step_bound hf hb hl hk i hse hi)

end BaseTrace

set_option backward.isDefEq.respectTransparency false in
theorem fibration_exclude_numeric [AlgebraicGeometry.IsIntegral X] [X.IsSeparated] [IsProjective π]
    [IsFinite f] [IsFinite b] [IsDominant b]
    (p : X ⟶ source K) (ho : p ≫ lineBase K = π) (hb : b ≫ lineBase K = lineBase K)
    (hc : f ≫ p = p ≫ b) [Flat (fibrationLift p f b hc)]
    (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hscale : ∀ i, degree ((c.ν i).lineMap (f.lineMap H)) = d * c.deg H i)
    (hpolar : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))
    (hn : ¬ LinePCF b)
    (hbound : ∃ B : ℤ, ∀ x : X, Order.height x = 1 → IsClosed {p x} → weight H x ≤ B)
    (hdeg : ∀ x : X, IsClosed {x} → (fibrationLift p f b hc).finrank
       (fibrationLift p f b hc x) ≤ d)
    (hk : LowCanonical c) : ¬ Tendsto (fun i => weight H (c.x i)) atTop atTop := by
  intro hg
  let a := fibrationTrace (c := c) p ho hc hbound hg
  have hrel := c.relation_of_degrees hf hscale
  apply a.exclude_of_relation hf ha hd hpolar hrel hb hn hk
    (Eventually.of_forall (fibration_separates p ho hb hc a (fun _ => rfl) hdeg))
  exact tendsto_atTop_mono (fun i => (c.curves i).degree_ge (c.prime i) ha) hg

end DML.ProjectivePlane
