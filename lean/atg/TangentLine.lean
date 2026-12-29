module

public import LineGerm
public import LineJets
public import KernelHyperplane

/-! Choose a line annihilated by the nonzero square-zero differential.
Any line through the vertex which maps into this line must coincide
with it. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)
    {p : space K} (hc : IsClosed {p}) (hfix : f p = p)
    (hnil : localIdeal f p 2 ≤ maximalIdeal ((space K).Os p)^2)
    {u : (space K).Os p} (hu : u ∈ maximalIdeal ((space K).Os p))
    (hne : germ f p hfix u ∉ maximalIdeal ((space K).Os p)^2)

omit [CharZero K] [IsAlgClosed K] in
theorem plane_embedding_dim {p : space K} (hc : IsClosed {p}) :
    embeddingDim ((space K).Os p) = 2 := by
  have := integral K
  have := (base K).isRegularLocalRing p
  have e := (base K).rdim_eq p
  rw [(rank_two (base K) (surface K)).rdim,height_zero_of_closed hc,zero_add,
    Scheme.coheight_of_regular] at e
  exact Nat.cast_injective (R := ℕ∞) e.symm

omit [CharZero K] [IsAlgClosed K] in
theorem germ_on_raw (s : (space K).Raw) :
    germ f p hfix (s p) = f.rawMap s p := by
  have aux {a : space K} (ha : f p = a) : f.mapOs' p a ha (s a) = f.rawMap s p := by
    subst a
    rfl
  exact aux hfix

include hf hc hnil hu hne

omit [CharZero K] in
theorem tangent_line :
    ∃ (m : Line K) (s : (space K).Raw), p ∈ m.carrier ∧ (hyperplane K).Reg s ∧
      (∀ z : space K, ¬ IsUnit (s z) ↔ z ∈ m.carrier) ∧
      f.rawMap s p ∈ maximalIdeal ((space K).Os p)^2 := by
  have := (base K).isRegularLocalRing p
  obtain ⟨σ,_,hσ⟩ := exists_stalk_coefficient_retraction (base K) p hc
  let a := PSpace.relX (Sp K) (ι := Fin 3)
  obtain ⟨c,hc',h₁,h₂⟩ := kernel_combination ((base K).spOs p) σ hσ (germ f p hfix)
    (germ_sub_mem (base K) f p hc hfix hf) (plane_embedding_dim hc)
    ((iterate_germ_mem_iff f p hfix 2 2).mpr hnil) hu hne (fun j => a j p)
  obtain ⟨m,hm⟩ := Line.of_combination c hc'
  let s := Equations.combination (base K) a c
  rw [← combination_stalk] at h₁ h₂
  refine ⟨m,s,(hm p).mp (mem_nonunits_iff.mp h₁),
    Equations.reg_combination _ _ (PSpace.reg_relX _) _,hm,?_⟩
  exact (germ_on_raw f hfix s) ▸ h₂

theorem tangent_coincidence [IsFinite f] {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K^d))
    (hs : (⇑f) ⁻¹' {p} = {p}) (l m : Line K)
    (hl : p ∈ l.carrier) (hm : p ∈ m.carrier) (hr : range (l.incl ≫ f) ⊆ m.carrier)
    {s : (space K).Raw} (hreg : (hyperplane K).Reg s)
    (he : ∀ w : space K, ¬ IsUnit (s w) ↔ w ∈ m.carrier)
    (hord : f.rawMap s p ∈ maximalIdeal ((space K).Os p)^2) :
    l.carrier = m.carrier := by
  have := (base K).isRegularLocalRing p
  obtain ⟨z,hz⟩ := (show p ∈ range l.incl from hl)
  have := linePsi_isLocalHom l z p hz
  have hψ := line_germ_square f hf hd hp hc hfix hs l m hr z hz u hu
  have ht := kernel_vanishes (germ f p hfix) (germ_sub_mem (base K) f p hc hfix hf)
    (plane_embedding_dim hc) ((iterate_germ_mem_iff f p hfix 2 2).mpr hnil)
    hu hne (l.incl.mapOs' z p hz) hψ (mem_nonunits_iff.mpr ((he p).mpr hm))
    (by rwa [germ_on_raw f hfix])
  rw [linePsi_rawMap] at ht
  exact of_not_not fun h => line_section_not_square l m h hc hl hm hz hreg he ht

end DML.ProjectivePlane
