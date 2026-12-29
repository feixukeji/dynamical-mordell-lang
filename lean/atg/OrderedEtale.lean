module

public import PolarizedBranch
public import OrbitPairs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift

/-! Ordered preimages in §7. Étale uniqueness keeps the last steps
distinct after evaluation at a point over the selected prime. At least
one whole history is then étale, independently of its length. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set Order
open OAI.NumberTheory.Vojta.Geometry

variable {X W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W] [X.IsSeparated]

theorem separate_over_etale (f : X ⟶ X) {a b : W ⟶ X} (he : a ≫ f = b ≫ f)
    {Ω : Type} [Field Ω] (w : W.pt Ω) (ht : f.EtaleAt (a w.support))
    (hw : a.pt w = b.pt w) : a = b := by
  let p := W.ptOs w.support
  have hp : a.pt p = b.pt p := by
    apply ht.ext_local (p := w.evalOs)
    · rw [Scheme.pt.support_pt,Scheme.pt.support_ptOs]
    · rw [← Scheme.pt.pt_map,← Scheme.pt.pt_map,w.ptOs_map_evalOs]
      exact hw
    · rw [← Scheme.pt.pt_comp,he,Scheme.pt.pt_comp]
  have h := congrArg (fun t => Scheme.pt.map t (W.toFn w.support)) hp
  change (a.pt p).map _ = (b.pt p).map _ at h
  rw [← Scheme.pt.pt_map,← Scheme.pt.pt_map,W.map_toFn] at h
  exact ext_of_isDominant W.ptFn.hom (congrArg Scheme.pt.hom h)

theorem ordered_avoid (f : X ⟶ X) {x : X} {n d : ℕ}
    (hn : Late f x n) (hd : Few f ((⇑f)^[n] x) d)
    (z : Fin (d+1) → (W ⟶ X)) (hi : Function.Injective z)
    (G : W ⟶ X) (he : ∀ i, z i ≫ f = G)
    (t : W) (ht : G t = (⇑f)^[n+1] x) : ∃ i, z i t ≠ (⇑f)^[n] x := by
  by_contra! hall
  let w := W.ptRes t
  have hw : w.support = t := Scheme.pt.support_ptRes _
  have hg : (G.pt w).support = f ((⇑f)^[n] x) := by
    rw [Scheme.pt.support_pt,hw,ht,iterate_succ_apply']
  apply Nat.not_succ_le_self d
  apply hd (G.pt w) hg (fun i => (z i).pt w)
  · intro i j hij
    apply hi
    apply separate_over_etale f ((he i).trans (he j).symm) w _ hij
    apply hn.1
    rw [hw,← Scheme.Hom.comp_apply,he,ht]
  · intro i
    rw [Scheme.pt.support_pt,hw,hall]
  · intro i
    rw [← Scheme.pt.pt_comp,he]

theorem ordered_etale {K : Type} [Field K] (π : X ⟶ Sp K) [Smooth π]
    (f : X ⟶ X) [IsFinite f] {x : X} (hx : height x = 1) {n d : ℕ}
    (hn : Late f x n) (hd : Few f ((⇑f)^[n] x) d)
    (l : ℕ) (u : Fin (d+1) → (W ⟶ X))
    (hi : Function.Injective (fun i => u i ≫ morphismIterate f l))
    (G : W ⟶ X) (he : ∀ i, u i ≫ morphismIterate f (l+1) = G)
    (t : W) (ht : G t = (⇑f)^[n+1] x) :
    ∃ i, (morphismIterate f (l+1)).EtaleAt (u i t) := by
  obtain ⟨i,h⟩ := ordered_avoid f hn hd _ hi G
    (fun i => by rw [Category.assoc]; exact he i) t ht
  rw [Scheme.Hom.comp_apply,iterate_apply] at h
  exact ⟨i,etale_history π f hx hn (u i t) l
    (by rw [← iterate_apply,← Scheme.Hom.comp_apply,he,ht]) h⟩

end DML.Ramification
