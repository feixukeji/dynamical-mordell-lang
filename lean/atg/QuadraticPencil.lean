module

public import TangentLine
public import MaximalTangent

/-! On a quadratic plane map a maximally attracting point with singleton
fixed fibre gives either the pencil of lines or a totally invariant line. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] (hf : f ≫ base K = base K)
    {p : space K} (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p})
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (hnil : localIdeal f p 2 ≤ maximalIdeal ((space K).Os p)^2)

include hf hc hs hp hnil in
theorem quadratic_invariant [IsDominant f] (hfix : f p = p)
    {u : (space K).Os p} (hu : u ∈ maximalIdeal ((space K).Os p))
    (hne : germ f p hfix u ∉ maximalIdeal ((space K).Os p)^2) :
    ∃ m : Line K, p ∈ m.carrier ∧ (⇑f) ⁻¹' m.carrier = m.carrier := by
  obtain ⟨m,s,hm,hreg,he,hord⟩ := tangent_line f hf hc hfix hnil hu hne
  have hback (q : space K) (hq : IsClosed {q}) (hqm : f q ∈ m.carrier) (hneq : p ≠ q) :
      ∃ l : Line K, q ∈ l.carrier ∧ l.carrier = m.carrier ∧ f '' l.carrier = m.carrier := by
    obtain ⟨l,hl,hql⟩ := Line.through hc hq hneq
    obtain ⟨z,hz⟩ := (show p ∈ range l.incl from hl)
    obtain ⟨w,hw⟩ := (show q ∈ range l.incl from hql)
    have := l.closed_immersion
    have hcl := IntegralFibers.reflects_closed l.incl z (by rwa [hz])
    have hwz : w ≠ z := fun e => hneq (hz.symm.trans ((congrArg l.incl e.symm).trans hw))
    have hmem : (l.incl ≫ f).rawMap s z ∈ maximalIdeal ((source K).Os z)^2 := by
      rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply,Scheme.Hom.rawMap_apply l.incl]
      have ho : f.rawMap s (l.incl z) ∈ maximalIdeal ((space K).Os (l.incl z))^2 := by rwa [hz]
      have ht := Ideal.mem_map_of_mem (l.incl.mapOs z) ho
      rw [Ideal.map_pow] at ht
      exact Ideal.pow_right_mono (map_maximalIdeal_le _) _ ht
    have hnon : ¬ IsUnit ((l.incl ≫ f).rawMap s w) := by
      rw [(l.incl ≫ f).isUnit_rawMap,Scheme.Hom.comp_apply,hw]
      exact (he _).mpr hqm
    have := Line.integral_source K
    have hzero := section_zero_of_order_and_nonunit (lineBase K) (Line.source_smooth K) _ 2
      (line_image_degree f hp l) (hreg.pull _) hcl hwz hmem hnon
    have hr := l.contained m he f hzero
    exact ⟨l,hql,tangent_coincidence f hf hc hfix hnil hu hne (by decide : 1 < 2)
      hp hs l m hl hm hr hreg he hord,line_image_eq f l m hr⟩
  have hsub : (⇑f) ⁻¹' m.carrier ⊆ m.carrier := by
    apply Line.preimage_le_of_closed
    intro q hq hqm
    by_cases h : p = q
    · rwa [← h]
    obtain ⟨_,h₁,h₂,_⟩ := hback q hq hqm h
    exact h₂.le h₁
  obtain ⟨r,hr,hrp,hcr⟩ := m.second_image hc hm
  obtain ⟨q,hq⟩ := f.surjective r
  have hq' : IsClosed {q} := IntegralFibers.reflects_closed f q (by rwa [hq])
  have hn : p ≠ q := fun e => hrp (hq.symm.trans ((congrArg f e.symm).trans hfix))
  obtain ⟨l,_,hl,hl'⟩ := hback q hq' (by rwa [hq]) hn
  rw [hl] at hl'
  exact ⟨m,hm,Subset.antisymm hsub (fun x hx => hl'.le (mem_image_of_mem _ hx))⟩

include hf hc hs hp hnil in
theorem quadratic_nilpotent [IsDominant f] :
    Pencil f p 2 ∨ ∃ m : Line K, p ∈ m.carrier ∧ (⇑f) ⁻¹' m.carrier = m.carrier := by
  have hfix : f p = p := hs.ge (mem_singleton _)
  by_cases h : ∀ u ∈ maximalIdeal ((space K).Os p),
      germ f p hfix u ∈ maximalIdeal ((space K).Os p)^2
  · exact Or.inl (pencil_of_full f hf hp hc hs ((iterate_germ_mem_iff f p hfix 1 2).mp h))
  push Not at h
  obtain ⟨u,hu,hn⟩ := h
  exact Or.inr (quadratic_invariant f hf hc hs hp hnil hfix hu hn)

include hf hc hs hp in
theorem quadratic_maximal [IsDominant f] (h : MaximalAttraction f p 2) :
    Pencil f p 2 ∨ ∃ m : Line K, p ∈ m.carrier ∧ (⇑f) ⁻¹' m.carrier = m.carrier := by
  have := integral K
  have h2 := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [h2.rdim,h2.rdim])
  have hd := (by decide : 1 < (2:ℕ))
  have hr := polarized_rank (base K) (surface K) f hf (ample K) hd hp
  exact quadratic_nilpotent f hf hc hs hp
    (maximal_tangent (base K) (surface K) f hc (hs.ge (mem_singleton _)) hd hr hf h)

end DML.ProjectivePlane
