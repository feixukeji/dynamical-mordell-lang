module

public import JacobianChain
public import CanonicalFloor
public import SplitDegree
public import ProjectiveExt
public import DirectionCritical

/-! Two last steps in an unramified fibre cannot agree at a closed
point. The other step then has an entirely étale history. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set IsLocalRing Function Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] {X D : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral D]
    {π : X ⟶ Sp K} [IsProjective π] {q : D ⟶ Sp K} [IsProjective q]
    (h : SmoothN π 1) (w : SmoothN q 1)
    (f : X ⟶ X) (hf : f ≫ π = π)
    {x : X} {n : ℕ}
    (hn : ProjectivePlane.DirectionLate f x n)
    (k : ℕ) (u : Fin 2 → (D ⟶ X)) (hu : ∀ i, u i ≫ π = q)
    (hi : Function.Injective (fun i => u i ≫ morphismIterate f (k+n)))
    (G : D ⟶ X) (he : ∀ i, u i ≫ morphismIterate f (k+n+1) = G)

include hf hn hu hi he
omit [AlgebraicGeometry.IsIntegral X]

set_option maxHeartbeats 600000 in
theorem pair_etale (t : D) (ht : IsClosed {t}) (hit : G t = (⇑f)^[n+1] x) :
    ∃ i, (morphismIterate f (k+n+1)).EtaleAt (u i t) := by
  have := IsProjective.isProper π
  have := sep_of_sep π
  have := IsProjective.isProper q
  let z (i) := u i ≫ morphismIterate f (k+n)
  have hz (i) : z i ≫ f = G := by unfold z; rw [Category.assoc]; exact he i
  have ho (i) : z i ≫ π = q := by unfold z; rw [Category.assoc,iterate_over f π hf,hu]
  have hd (i) : f (z i t) = (⇑f)^[n+1] x := by rw [← Scheme.Hom.comp_apply,hz,hit]
  have hm : ∃ i, z i t ≠ (⇑f)^[n] x := by
    by_contra! hall'
    let v := pointOfClosedPoint q t ht
    have hv : v ≫ q = 𝟙 _ := pointOfClosedPoint_comp ..
    let a : D.pt K := ⟨v⟩
    have ha : a.support = t := pointOfClosedPoint_apply ..
    apply (by decide : (0 : Fin 2) ≠ 1)
    apply hi
    apply separate_over_etale f ((hz 0).trans (hz 1).symm) a
    · rw [ha]
      exact hn.1 _ (hd _)
    · apply Scheme.pt.ext
      apply DML.equal_on_sections π (v ≫ z 0) (v ≫ z 1)
        (by rw [Category.assoc,ho,hv]) (by rw [Category.assoc,ho,hv]) (closedPoint K)
      change z 0 a.support = z 1 a.support
      rw [ha,hall',hall']
  obtain ⟨i,hne⟩ := hm
  exact ⟨i,ProjectivePlane.direction_etale_history f hn _ _ (by rw [← iterate_apply,← Scheme.Hom.comp_apply,he,hit])
    (by rw [← iterate_apply]; exact hne)⟩

include h w in
theorem pair_jacobian (t : D) (ht : IsClosed {t})
    (hx : (u 0 ≫ morphismIterate f k) t = x) :
    ∃ i, (u 0 ≫ morphismIterate f k).mapOs t
      (h.jacobian h hf ((u 0 ≫ morphismIterate f k) t)) ∣ h.jacobian w (hu i) t := by
  let p := u 0 ≫ morphismIterate f k
  have hp : p ≫ π = q := by unfold p; rw [Category.assoc,iterate_over f π hf,hu]
  have e : p ≫ morphismIterate f (n+1) = G := by
    unfold p
    rw [Category.assoc,iterate_add_hom,← Nat.add_assoc,he]
  have hG : G ≫ π = q := by rw [← e,Category.assoc,iterate_over f π hf,hp]
  have hit : G t = (⇑f)^[n+1] x := by
    rw [← e,Scheme.Hom.comp_apply,iterate_apply,show p t = x from hx]
  obtain ⟨i,het⟩ := pair_etale f hf hn k u hu hi G he t ht hit
  have hdiv := jacobian_middle h w hf p hp n G hG e t
  have ho := iterate_over f π hf (k+n+1)
  rw [jacobian_chain h w _ (hu i) _ ho _ hG (he i)] at hdiv
  exact ⟨i,((h.isUnit_jacobian h ho het).map ((u i).mapOs t)).dvd_mul_right.mp hdiv⟩

end DML.Ramification
