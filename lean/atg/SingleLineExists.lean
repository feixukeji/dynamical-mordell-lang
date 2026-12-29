import MovingKernel
import MovingFibre
import SingletonGeometry

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem single_line_unique {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    {p : space K} (hs : Sole f p) (hn : ¬ FullAt f p)
    (l l' : Line K) (hl : p ∈ l.carrier) (hl' : p ∈ l'.carrier)
    (h : SingleLine f l) (h' : SingleLine f l') : l.carrier = l'.carrier := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨m',hm'⟩ := h'
  have hr (a b : Line K) (hab : (⇑f) ⁻¹' b.carrier = a.carrier) :
      range (a.incl ≫ f) ⊆ b.carrier := by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hab.ge (mem_range_self _)
  exact source_lines_unique hf (by decide : 1 < (2:ℕ)) hp hs.1 hs.2 hn
    l m l' m' hl hl' (hr _ _ hm) (hr _ _ hm')

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem single_line_exists {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    {p : space K} (hp0 : p ∈ exceptionalPoints f) (hn : ¬ FullAt f p) :
    ∃ l : Line K, SingleLine f l ∧ p ∈ l.carrier := by
  classical
  have hs := sole_of_exceptional hp0
  obtain ⟨m,hmp,s,hsr,hse,hs2⟩ := moving_kernel f hf hp hp0
  have hback (q : space K) (hq : IsClosed {q}) (hqm : f q ∈ m.carrier) (hne : p ≠ q) :
      ∃ l : Line K, p ∈ l.carrier ∧ q ∈ l.carrier ∧ range (l.incl ≫ f) ⊆ m.carrier := by
    obtain ⟨l,hl,hql⟩ := Line.through hs.1 hq hne
    obtain ⟨z,hz⟩ := (show p ∈ range l.incl from hl)
    obtain ⟨w,hw⟩ := (show q ∈ range l.incl from hql)
    have := l.closed_immersion
    have := Line.integral_source K
    have hcl := IntegralFibers.reflects_closed l.incl z (hz ▸ hs.1)
    have hwz : w ≠ z := fun e => hne (hz.symm.trans ((congrArg l.incl e.symm).trans hw))
    have hmem : (l.incl ≫ f).rawMap s z ∈ maximalIdeal ((source K).Os z)^2 := by
      rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, Scheme.Hom.rawMap_apply l.incl]
      have ht : f.rawMap s (l.incl z) ∈ maximalIdeal ((space K).Os (l.incl z))^2 := by
        rwa [hz]
      have hh := Ideal.mem_map_of_mem (l.incl.mapOs z) ht
      rw [Ideal.map_pow] at hh
      exact Ideal.pow_right_mono (map_maximalIdeal_le _) _ hh
    have hnon : ¬ IsUnit ((l.incl ≫ f).rawMap s w) := by
      rw [(l.incl ≫ f).isUnit_rawMap, Scheme.Hom.comp_apply, hw]
      exact (hse _).mpr hqm
    have hzero := section_zero_of_order_and_nonunit (lineBase K) (Line.source_smooth K) _ 2
      (line_image_degree f hp l) (hsr.pull _) hcl hwz hmem hnon
    exact ⟨l,hl,hql,l.contained m hse f hzero⟩
  obtain ⟨r,hr,hrp,hcr⟩ := m.second_image (image_closed f hs.1) hmp
  obtain ⟨q,hq⟩ := f.surjective r
  have hqc : IsClosed {q} := IntegralFibers.reflects_closed f q (by rwa [hq])
  have hnq : p ≠ q := fun e => hrp (hq.symm.trans (congrArg f e.symm))
  obtain ⟨l,hl,hql,hlim⟩ := hback q hqc (by rwa [hq]) hnq
  refine ⟨l,⟨m,Subset.antisymm (line_preimage_le f l m ?_) ?_⟩,hl⟩
  · intro z hz hzm
    by_cases he : p = z
    · rwa [← he]
    obtain ⟨l',hl',hz',hlim'⟩ := hback z hz hzm he
    have heq := source_lines_unique hf (by decide : 1 < (2:ℕ)) hp hs.1 hs.2 hn
      l m l' m hl hl' hlim hlim'
    exact heq.ge hz'
  · intro z hz
    exact hlim (show f z ∈ range (l.incl ≫ f) from by
      obtain ⟨w,rfl⟩ := hz
      exact ⟨w,Scheme.Hom.comp_apply ..⟩)

end DML.ProjectivePlane
