module

public import LineParam
public import LineKernel
public import LineThrough

/-! A linear equation defines the image of a split inclusion of the projective line. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped Matrix

set_option backward.isDefEq.respectTransparency false in
theorem combination_relMat_iff {K : Type} [Field K] [IsAlgClosed K]
    (A : Matrix (Fin 3) (Fin 2) Γ(Sp K, ⊤)) (h : PSpace.MatInj A)
    (c : Fin 3 → K) (hc : c ≠ 0)
    (he : ∀ v : Fin 2 → K, ∑ i, c i *
      ((A.map (⟨𝟙 _⟩ : (Sp K).pt K).evalTop) *ᵥ v) i = 0) :
    ∀ p : space K, IsClosed {p} →
      (¬ IsUnit ((DML.Equations.combination (base K) (PSpace.relX (Sp K)) c) p) ↔
        p ∈ Set.range (PSpace.relMat A h).hom) := by
  classical
  let b : (Sp K).pt K := ⟨𝟙 _⟩
  let B : Matrix (Fin 3) (Fin 2) K := A.map b.evalTop
  let t := DML.Equations.combination (base K) (PSpace.relX (Sp K)) c
  intro p hp
  let x := closedRelativePoint p hp
  let v : Fin 3 → K := fun i => x.val.eval (PSpace.relX (Sp K) i)
  have hv : PSpace.Rep (PSpace.relPt x) v := (PSpace.hasCoords_relX (Sp K)).rep x.val
  have hxover : x.val.hom ≫ base K = 𝟙 _ := by
    have hh := congrArg Scheme.pt.hom x.property
    exact hh
  have hval : x.val.eval t = ∑ i, c i * v i :=
    DML.Equations.evaluate _ _ _ _ hxover
  have hunit : ¬ IsUnit (t p) ↔ x.val.eval t = 0 := by
    rw [Scheme.pt.eval_eq_zero_iff]
    change ¬ IsUnit (t p) ↔ t (closedRelativePoint p hp).val.support ∈ _
    rw [closedRelativePoint_support]
    exact mem_nonunits_iff.symm
  rw [hunit, hval]
  constructor
  · intro hz
    have hr : v ∈ Set.range B.mulVec := annihilated_mem_range (h.map b.evalTop) hc he v hz
    have hx : x ∈ Set.range (PSpace.relMat A h).pt :=
      (PSpace.relMat_pt_range A h hv).mpr hr
    obtain ⟨y, hy⟩ := hx
    refine ⟨y.val.support, ?_⟩
    have hh := congrArg
      (fun t : (PSpace.rel (Fin 3) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K) => t.val.support) hy
    change (PSpace.relMat A h).hom y.val.support = x.val.support at hh
    exact hh.trans (closedRelativePoint_support p hp)
  · rintro ⟨y, hy⟩
    have : IsClosedImmersion (PSpace.relMat A h).hom :=
      PSpace.isClosedImmersion_relMat A h
    have hyc : IsClosed {y} := by
      have hh : (⇑(PSpace.relMat A h).hom) ⁻¹' {p} = {y} := by
        ext z
        change (PSpace.relMat A h).hom z = p ↔ z = y
        rw [← hy]
        exact (PSpace.relMat A h).hom.isEmbedding.injective.eq_iff
      rw [← hh]
      exact hp.preimage (PSpace.relMat A h).hom.continuous
    let u : (PSpace.rel (Fin 2) (Sp K)).X.pt K :=
      ⟨pointOfClosedPoint (PSpace.rel (Fin 2) (Sp K)).π y hyc⟩
    have hu : u.hom ≫ (PSpace.rel (Fin 2) (Sp K)).π = 𝟙 _ :=
      pointOfClosedPoint_comp _ _ _
    let u' : (PSpace.rel (Fin 2) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K) :=
      ⟨u, Scheme.pt.ext hu⟩
    have hx : (PSpace.relMat A h).pt u' = x := by
      apply Subtype.ext
      apply Scheme.pt.rational_ext (PSpace.rel (Fin 3) (Sp K)).π
      · exact ((PSpace.relMat A h).pt u').property.trans
          (show (⟨𝟙 _⟩ : (Sp K).pt K) = Sp.pt (RingHom.id K) from Scheme.pt.ext (by change 𝟙 (Sp K) = Sp.map (RingHom.id K); rw [Sp.map_id]))
      · exact x.property.trans
          (show (⟨𝟙 _⟩ : (Sp K).pt K) = Sp.pt (RingHom.id K) from Scheme.pt.ext (by change 𝟙 (Sp K) = Sp.map (RingHom.id K); rw [Sp.map_id]))
      · change (PSpace.relMat A h).hom (u.support) = x.val.support
        rw [show u.support = y from pointOfClosedPoint_apply _ _ _ _, hy,
          closedRelativePoint_support]
    have hr := (PSpace.relMat_pt_range A h hv).mp ⟨u', hx⟩
    obtain ⟨w, hw⟩ := hr
    change (A.map b.evalTop) *ᵥ w = v at hw
    change ∑ i, c i * v i = 0
    rw [← hw]
    exact he w

set_option backward.isDefEq.respectTransparency false in
theorem combination_zero_locus {K : Type} [Field K] [IsAlgClosed K]
    (c : Fin 3 → K) (hc : c ≠ 0) :
    ∃ (A : Matrix (Fin 3) (Fin 2) Γ(Sp K, ⊤)) (h : PSpace.MatInj A),
      ∀ p : space K, IsClosed {p} →
        (¬ IsUnit ((DML.Equations.combination (base K) (PSpace.relX (Sp K)) c) p) ↔
          p ∈ Set.range (PSpace.relMat A h).hom) := by
  classical
  let l := dotProductBilin K K c
  have hl : l ≠ 0 := by
    intro h
    apply hc
    funext i
    have hi := DFunLike.congr_fun h (Pi.single i 1)
    simpa [l, dotProductBilin, dotProduct_single_one] using hi
  have hd : Module.finrank K ↥l.ker = 2 := by
    have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    have hh' : Module.finrank K (Fin 3 → K) = 3 := by simp
    rw [hh'] at hh
    omega
  let b := Module.finBasisOfFinrankEq K ↥l.ker hd
  let A₀ : Matrix (Fin 3) (Fin 2) K := fun i j => (b j : Fin 3 → K) i
  have hi : LinearIndependent K A₀.col := by
    change LinearIndependent K (fun j => (b j : Fin 3 → K))
    exact b.linearIndependent.map' l.ker.subtype (LinearMap.ker_eq_bot.mpr l.ker.subtype_injective)
  have h₀ : PSpace.MatInj A₀ := matInj_of_independent A₀ hi
  let A := A₀.map (Sp.global (R := K)).toRingHom
  have hA : PSpace.MatInj A := h₀.map _
  have hmap : A.map (⟨𝟙 _⟩ : (Sp K).pt K).evalTop = A₀ := by
    ext i j
    simp [A, Scheme.pt.evalTop]
  have hcol : ∀ j : Fin 2, ∑ i, c i * A₀ i j = 0 := by
    intro j
    exact (b j).property
  refine ⟨A, hA, combination_relMat_iff A hA c hc ?_⟩
  rw [hmap]
  exact annihilates_mulVec_of_columns hcol

end DML.ProjectivePlane
