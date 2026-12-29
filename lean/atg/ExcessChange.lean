import LocalLengthChange
import BoundaryCycles

/-! Periodic degree excess is preserved and reflected under
arbitrary extensions of algebraically closed fields. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open DML.Extension
variable {F : Type} [Field F] [IsAlgClosed F]
    (e : Sp F ⟶ Sp K) (f : space K ⟶ space K) [IsFinite f] (g : space F ⟶ space F)
    (he : g ≫ dropPlane e = dropPlane e ≫ f)
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (m : Line F) (h : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)

include he h

omit [IsAlgClosed K] [CharZero K] [IsAlgClosed F] [IsFinite f] in
theorem line_invariant_change :
    (⇑g) ⁻¹' m.carrier = m.carrier ↔ (⇑f) ⁻¹' l.carrier = l.carrier := by
  have : AlgebraicGeometry.Surjective e := ⟨Function.surjective_to_subsingleton _⟩
  have : AlgebraicGeometry.Surjective (dropPlane e) :=
    MorphismProperty.of_isPullback (plane_square e).flip this
  have eq : (⇑g) ⁻¹' m.carrier = (⇑(dropPlane e)) ⁻¹' ((⇑f) ⁻¹' l.carrier) := by
    rw [← h]
    ext z
    simp only [mem_preimage,← Scheme.Hom.comp_apply,he]
  rw [eq,← h]
  exact (dropPlane e).surjective.preimage_injective.eq_iff

include hf hg hd hp in
theorem excess_change : PeriodicExcess g m d ↔ PeriodicExcess f l d := by
  let j := dropPlane e
  have sq := plane_square e
  have hl (z : space F) (hz : IsClosed {j z}) (n : ℕ) :
      localLength (morphismIterate g n) z = localLength (morphismIterate f n) (j z) := by
    have : IsFinite (morphismIterate f n) := by
      induction n with
      | zero => rw [morphismIterate]; infer_instance
      | succ n ih => rw [morphismIterate]; infer_instance
    exact localLength_change (base K) (base F) j e sq _ _ (iterate_compatible j he n) hz
  have eq (z : space F) (n : ℕ) :
      j (morphismIterate g n z) = morphismIterate f n (j z) := by
    rw [← Scheme.Hom.comp_apply,iterate_compatible j he,Scheme.Hom.comp_apply]
  constructor
  · rintro ⟨z,n,hz,hc,hn,hfix,hlen⟩
    obtain ⟨y,hy,_⟩ := Picard.planeChart_boundary K 0
    have hz' := closed_image_periodic (base K) (base F) j e sq f hf g hg he (surface K)
      (ample K) hd hp y hy hc hn (by rw [← iterate_apply]; exact hfix)
    exact ⟨j z,n,h.ge hz,hz',hn,(eq z n).symm.trans (congrArg j hfix),
      hlen.trans_eq (hl z hz' n)⟩
  rintro ⟨p,n,hp',hc,hn,hfix,hlen⟩
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq p
    (Classical.ofNonempty : Sp F) (Subsingleton.elim ..)
  have hzc : IsClosed {j z} := by rw [show j z = p from hz]; exact hc
  refine ⟨z,n,h.le (show j z ∈ l.carrier from hz.symm ▸ hp'),
    (fiber_finite_closed (base K) (base F) j e sq _ hc).2 z hz,hn,?_,?_⟩
  · have h₁ : morphismIterate g n z ∈ (⇑j) ⁻¹' {p} := by
      change j (morphismIterate g n z) = p
      rw [eq,show j z = p from hz,hfix]
    have h₂ : z ∈ (⇑j) ⁻¹' {p} := hz
    rw [fiber_eq_singleton (base K) (base F) j e sq _ hc] at h₁ h₂
    exact (mem_singleton_iff.mp h₁).trans (mem_singleton_iff.mp h₂).symm
  · rw [hl z hzc,show j z = p from hz]; exact hlen

end DML.ProjectivePlane
