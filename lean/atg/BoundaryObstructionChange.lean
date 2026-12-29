import OriginalBoundary

/-! Transport the same boundary point, including the possible
motion of that point and the period condition when it is fixed. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open DML.Extension
variable {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (e : Sp F ⟶ Sp K)
    {f : space K ⟶ space K} {g : space F ⟶ space F} {d : ℕ}
    (he : g ≫ dropPlane e = dropPlane e ≫ f)
    {l : Line K} {m : Line F} (hl : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)

theorem fixed_exceptional_fibre {X : Scheme.{0}} {v : X ⟶ X} [IsFinite v] [IsDominant v]
    {z : X} (hz : z ∈ exceptionalPoints v) (hfix : v z = z) :
    (⇑v) ⁻¹' {z} = {z} :=
  Subset.antisymm (fun _ h => unique_before v hz h hfix) (singleton_subset_iff.mpr hfix)

include he in
omit [CharZero K] [CharZero F] [IsAlgClosed F] in
theorem closed_fixed_change {z : space F} (hc : IsClosed {dropPlane e z}) :
    g z = z ↔ f (dropPlane e z) = dropPlane e z := by
  let j := dropPlane e
  have hcomm : j (g z) = f (j z) :=
    (Scheme.Hom.comp_apply g j z).symm.trans (by rw [show g ≫ j = j ≫ f from he]; rfl)
  refine ⟨fun h => hcomm.symm.trans (congrArg j h),fun h => ?_⟩
  have h₁ : g z ∈ (⇑j) ⁻¹' {j z} := hcomm.trans h
  have h₂ : z ∈ (⇑j) ⁻¹' {j z} := rfl
  rw [fiber_eq_singleton (base K) (base F) j e (plane_square e) _ hc] at h₁ h₂
  exact (mem_singleton_iff.mp h₁).trans (mem_singleton_iff.mp h₂).symm

variable [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hg : g ≫ base F = base F) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hi : (⇑f) ⁻¹' l.carrier = l.carrier)

include he hl

omit [IsDominant f] in
theorem boundary_obstruction_up (h : BoundaryObstruction f l d) : BoundaryObstruction g m d := by
  obtain ⟨p,hpl,hm,hs,hfix⟩ := h
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback (plane_square e) p
    (Classical.ofNonempty : Sp F) (Subsingleton.elim ..)
  subst p
  have hcz := maximal_up (base _) (base _) _ e (plane_square e) f g he hm
  refine ⟨z,hl.le hpl,hcz,(strict_returns_change e f g he hm.1 d).mpr hs,fun hz' => ?_⟩
  obtain ⟨B,hB⟩ := hfix ((closed_fixed_change e he hm.1).mp hz')
  obtain ⟨C,hC⟩ := lift_frame e he hl hcz.1 B
  exact ⟨C,hC.mpr hB⟩

include hf hg hd hp hi in
theorem boundary_obstruction_down (h : BoundaryObstruction g m d) : BoundaryObstruction f l d := by
  obtain ⟨z,hz,hcy,hs,hfix⟩ := h
  obtain ⟨y,hy,_⟩ := Picard.planeChart_boundary K 0
  have hm := maximal_down (base K) (base F) _ e (plane_square e) f g he
    (surface K) hf hg (ample K) hd hp y hy hcy
  refine ⟨_,hl.ge hz,hm,(strict_returns_change e f g he hm.1 d).mp hs,fun hfz => ?_⟩
  have hg' := (closed_fixed_change e he hm.1).mpr hfz
  obtain ⟨B⟩ := boundary_frame_exists hf hd hp hi hm.1 (hl.ge hz)
    (fixed_exceptional_fibre (maximal_subset _ _ hm) hfz)
  obtain ⟨C,hC⟩ := lift_frame e he hl hcy.1 B
  exact ⟨B,hC.mp ((C.test hg hd hcy.1 hg').mp (hfix hg'))⟩

end DML.ProjectivePlane
