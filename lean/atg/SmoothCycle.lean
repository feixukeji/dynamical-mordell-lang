module

public import StalkCandidate

/-! If a residue orbit avoids the nonsmooth locus of the model map,
Hensel lifting supplies every required predecessor. -/
@[expose] public noncomputable section
namespace DML.Stalk
open AlgebraicGeometry CategoryTheory IsLocalRing Function
variable {X : Scheme.{0}}

theorem smooth_iterate (F : X ⟶ X) {x : X} (n : ℕ)
    (hs : ∀ i < n, F.SmoothAt ((⇑F)^[i] x)) :
    (morphismIterate F n).SmoothAt x := by
  induction n with
  | zero =>
    rw [morphismIterate]
    exact Scheme.Hom.smoothAt _ _
  | succ n ih =>
    rw [morphismIterate]
    apply (ih (fun i hi => hs i (by omega))).comp
    rw [iterate_apply]
    exact hs n (by omega)

theorem smooth_predecessors {A k : Type} [CommRing A] [HenselianLocalRing A]
    [Field k] (π : A →+* k) [IsLocalHom π] (hπ : Surjective π)
    (G : X ⟶ X) (u : Sp A ⟶ X) (hs : G.SmoothAt (u (closedPoint A)))
    (he : (Sp.map π ≫ u) ≫ G = Sp.map π ≫ u) :
    HasPredecessors G u := by
  let y : X.pt A := ⟨u⟩
  let x := y.map π
  have hx : G.pt x = x := Scheme.pt.ext he
  have hs' : G.SmoothAt x.support := by rw [show x = y.map π from rfl,y.support_map]; exact hs
  have iter (n : ℕ) : (morphismIterate G n).pt x = x := by
    induction n with
    | zero =>
      rw [morphismIterate]
      exact Scheme.pt.ext (Category.comp_id _)
    | succ n ih => rw [morphismIterate,Scheme.pt.pt_comp,ih,hx]
  intro d
  have hd : (morphismIterate G d).SmoothAt x.support := by
    apply smooth_iterate
    intro i _
    have h := congrArg Scheme.pt.support (iter i)
    rw [Scheme.pt.support_pt,iterate_apply] at h
    rwa [h]
  obtain ⟨z,hz,hg⟩ := hd.exists_lift_henselian (x := x) hπ (y := y) (iter d)
  refine ⟨z.hom,?_,congrArg Scheme.pt.hom hg⟩
  change z.support = y.support
  rw [← z.support_map π,hz]
  exact y.support_map π

end DML.Stalk
