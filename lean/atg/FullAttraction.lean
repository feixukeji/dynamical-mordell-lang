module

public import LineIncidence

/-! In the extremal one-step case the line through the fixed point and
a second point maps into the line through their images. This conclusion
is proved for the actual relative plane. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (f : space K ⟶ space K)
    [IsFinite f] {d : ℕ} (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {p : space K} (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p})
    (ho : localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d)

include hp hc hs ho in
theorem full_line_image (l : Line K) (hl : p ∈ l.carrier) :
    ∃ m : Line K, p ∈ m.carrier ∧ range (l.incl ≫ f) ⊆ m.carrier := by
  have := l.closed_immersion
  obtain ⟨z,rfl⟩ := hl
  have hz := IntegralFibers.reflects_closed l.incl z hc
  obtain ⟨w,hw,hcl⟩ := Line.second_point z hz
  have hne : f (l.incl w) ≠ l.incl z := fun h =>
    hw (l.incl.isEmbedding.injective (show l.incl w = l.incl z from hs.le h))
  have hq : IsClosed {f (l.incl w)} :=
    image_closed f (by simpa using l.incl.isClosedMap _ hcl)
  obtain ⟨m,hm,hq'⟩ := Line.through hc hq hne.symm
  obtain ⟨s,hreg,heq⟩ := m.equation
  have hf : f (l.incl z) = l.incl z := hs.ge (mem_singleton _)
  have h₁ : ¬ IsUnit (s (f (l.incl z))) := (heq _).mpr (by rwa [hf])
  have h₂ : ¬ IsUnit (s (f (l.incl w))) := (heq _).mpr hq'
  exact ⟨m,hm,l.contained m heq f (line_vanishing f hp l hz hw ho hreg h₁ h₂)⟩

omit [CharZero K] [IsAlgClosed K] [IsFinite f] in
theorem image_carrier (l : Line K) : f '' l.carrier = range (l.incl ≫ f) := by
  rw [Line.carrier,← Set.range_comp]
  rfl

omit [CharZero K] [IsAlgClosed K] in
theorem line_image_eq (l m : Line K) (h : range (l.incl ≫ f) ⊆ m.carrier) :
    f '' l.carrier = m.carrier := by
  have := l.closed_immersion
  have := m.closed_immersion
  have := Line.integral_source K
  have := IsProjective.isProper (base K)
  let a := genericPoint (source K)
  have ha : Order.height a = 1 := by
    have e := Scheme.dim_eq_height (x := a) (fun z => genericPoint_specializes z)
    exact WithBot.coe_eq_coe.mp (e.symm.trans (Line.source_dim K))
  have hc (t : Line K) : closure {t.incl a} = t.carrier := by
    have := t.closed_immersion
    have he := (genericPoint_spec (source K)).image t.incl.continuous
    rw [image_univ,t.incl.isClosedMap.isClosed_range.closure_eq] at he
    exact he
  have h₁ : Order.height (m.incl a) = 1 := (m.incl.height_of_isClosedImmersion _).trans ha
  have h₂ : Order.height (f (l.incl a)) = 1 := (height_image (base K) f _).trans
    ((l.incl.height_of_isClosedImmersion _).trans ha)
  have hm : f (l.incl a) ∈ closure {m.incl a} := (hc m).ge (h (mem_range_self a))
  have he := prime_eq_of_mem h₁ h₂ hm
  rw [← hc l,← hc m,← he]
  have hg := (show IsGenericPoint (l.incl a) (closure {l.incl a}) from rfl).image f.continuous
  rw [(f.isClosedMap _ isClosed_closure).closure_eq] at hg
  exact hg.def.symm

include hp hc hs ho in
theorem full_pencil (l : Line K) (hl : p ∈ l.carrier) :
    ∃ m : Line K, p ∈ m.carrier ∧ f '' l.carrier = m.carrier := by
  obtain ⟨m,hm,h⟩ := full_line_image f hp hc hs ho l hl
  exact ⟨m,hm,line_image_eq f l m h⟩

end DML.ProjectivePlane
