module

public import OrderedEtale

/-! Chain rule in compatible trivializations. In the noncontracted
case of §7, the pullback of the one-step Jacobian divides at least
one coordinate Jacobian, as an actual element of the local ring. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Function Set Order
open OAI.NumberTheory.Vojta.Geometry

variable {X W S : Scheme.{0}} {π : X ⟶ S} {q : W ⟶ S} {m : ℕ}
    (h : SmoothN π m) (w : SmoothN q m)

theorem jacobian_chain (p : W ⟶ X) (hp : p ≫ π = q)
    (f : X ⟶ X) (hf : f ≫ π = π) (G : W ⟶ X) (hG : G ≫ π = q)
    (he : p ≫ f = G) (t : W) :
    h.jacobian w hG t =
      h.jacobian w hp t * p.mapOs t (h.jacobian h hf (p t)) := by
  subst G
  obtain ⟨z,hz⟩ := h.exists_chart (f (p t))
  apply (((h.volume_chart hz).map (f.mapOs (p t))).map (p.mapOs t)).mul_right_cancel
  have e := h.volume_pull w hG t z
  rw [Scheme.Hom.comp_mapOs] at e
  refine e.symm.trans ?_
  change w.volume t (p.mapOs t ∘ (f.mapOs (p t) ∘ z)) =
    _ * p.mapOs t (f.mapOs (p t) (h.volume (f (p t)) z))
  rw [h.volume_pull w hp,h.volume_pull h hf,map_mul,mul_assoc]

theorem jacobian_middle {f : X ⟶ X} (hf : f ≫ π = π)
    (p : W ⟶ X) (hp : p ≫ π = q) (n : ℕ)
    (G : W ⟶ X) (hG : G ≫ π = q) (he : p ≫ morphismIterate f (n+1) = G)
    (t : W) : p.mapOs t (h.jacobian h hf (p t)) ∣ h.jacobian w hG t := by
  have hp' : (p ≫ f) ≫ π = q := by rw [Category.assoc,hf,hp]
  have e : (p ≫ f) ≫ morphismIterate f n = G := by
    rw [← he,Nat.add_comm n 1,← iterate_add_hom,Category.assoc]
    simp [morphismIterate]
  rw [jacobian_chain h w _ hp' _ (iterate_over f π hf n) _ hG e,
    jacobian_chain h w _ hp _ hf _ hp' rfl]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _


theorem ordered_jacobian {K : Type} [Field K] [X.IsSeparated]
    [AlgebraicGeometry.IsIntegral W] {π : X ⟶ Sp K} {q : W ⟶ Sp K}
    (h : SmoothN π 2) (w : SmoothN q 2) (f : X ⟶ X) [IsFinite f] (hf : f ≫ π = π)
    {x : X} (hx : height x = 1) {n d : ℕ}
    (hn : Late f x n) (hd : Few f ((⇑f)^[n] x) d)
    (k : ℕ) (u : Fin (d+1) → (W ⟶ X)) (hu : ∀ i, u i ≫ π = q)
    (hi : Function.Injective (fun i => u i ≫ morphismIterate f (k+n)))
    (G : W ⟶ X) (he : ∀ i, u i ≫ morphismIterate f (k+n+1) = G)
    (t : W) (ht : (u 0 ≫ morphismIterate f k) t = x) :
    ∃ i, (u 0 ≫ morphismIterate f k).mapOs t
      (h.jacobian h hf ((u 0 ≫ morphismIterate f k) t)) ∣ h.jacobian w (hu i) t := by
  have := h.smooth
  let p := u 0 ≫ morphismIterate f k
  have hp : p ≫ π = q := by unfold p; rw [Category.assoc,iterate_over f π hf,hu]
  have e : p ≫ morphismIterate f (n+1) = G := by
    unfold p
    rw [Category.assoc,iterate_add_hom,← Nat.add_assoc,he]
  have hG : G ≫ π = q := by rw [← e,Category.assoc,iterate_over f π hf,hp]
  have hit : G t = (⇑f)^[n+1] x := by
    rw [← e,Scheme.Hom.comp_apply,iterate_apply,show p t = x from ht]
  obtain ⟨i,het⟩ := ordered_etale π f hx hn hd _ u hi G he t hit
  have hdiv := jacobian_middle h w hf p hp n G hG e t
  have ho := iterate_over f π hf (k+n+1)
  rw [jacobian_chain h w _ (hu i) _ ho _ hG (he i)] at hdiv
  exact ⟨i,((h.isUnit_jacobian h ho het).map ((u i).mapOs t)).dvd_mul_right.mp hdiv⟩

end DML.Ramification
