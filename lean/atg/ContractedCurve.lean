module

public import ContractedValue

/-! Locate an actual contracted irreducible curve over each critical
value of a birational surface self-map. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Order
open OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]

omit [AlgebraicGeometry.IsIntegral X] in
theorem nonclosed_in_fiber {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) (hq : ¬ f.QuasiFiniteAt x) :
    ∃ z, f z = f x ∧ ¬ IsClosed {z} := by
  by_contra! h
  let i := f.fiberι (f x)
  have : NoetherianSpace (f.fiber (f x)) := i.isEmbedding.isInducing.noetherianSpace
  have : T1Space (f.fiber (f x)) := by
    constructor
    intro w
    have hw : i w ∈ range (f.fiberι (f x)) := mem_range_self w
    rw [f.range_fiberι] at hw
    have he := (h _ hw).preimage i.continuous
    have eq : i ⁻¹' {i w} = {w} := by ext z; exact i.isEmbedding.injective.eq_iff
    rwa [eq] at he
  have := finite_t1_scheme (f.fiber (f x))
  exact hq (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
    (isClosed_compl_iff.mp (Set.toFinite ({f.asFiber x} : Set _)ᶜ).isClosed))

omit [AlgebraicGeometry.IsIntegral X] in
theorem nonclosed_in_open [AlgebraicGeometry.IsNoetherian X]
    (f : X ⟶ X) [LocallyOfFiniteType f] (U : X.Opens)
    (x : X) (hu : x ∈ U) (hq : ¬ f.QuasiFiniteAt x) :
    ∃ z ∈ U, f z = f x ∧ ¬ IsClosed {z} := by
  have : AlgebraicGeometry.IsNoetherian U.toScheme :=
    { LocallyOfFiniteType.isLocallyNoetherian U.ι, QuasiCompact.compactSpace_of_compactSpace U.ι with }
  obtain ⟨w,hw,hw'⟩ := nonclosed_in_fiber (U.ι ≫ f) ⟨x,hu⟩ (fun h =>
    hq ((Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion
      (f := U.ι) (g := f) (x := ⟨x,hu⟩)).mp h))
  let z := U.ι w
  have hz : f z = f x := hw
  have hz' : ¬ IsClosed {z} := fun h =>
    hw' (by
      have e : U.ι ⁻¹' {z} = {w} := by ext a; exact U.ι.isEmbedding.injective.eq_iff
      rw [← e]
      exact h.preimage U.ι.continuous)
  exact ⟨z,w.property,hz,hz'⟩

variable {K : Type} [Field K]

theorem birat_critical_curve_in (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) (x : X) (hc : ¬ f.SmoothAt x)
    (U : X.Opens) (hu : x ∈ U) :
    IsClosed {f x} ∧ ∃ C : IrreducibleCloseds X, height C = 1 ∧ f '' (C : Set X) = {f x} ∧ ((C : Set X) ∩ U).Nonempty := by
  have := qp_noetherian π
  have := IsQuasiProjective.locallyOfFiniteType π
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation f := Scheme.Hom.fp_iff_forall_fpAt.mpr fun z =>
    Scheme.Hom.FPAt.of_comp (g := π) (by rw [hf]; exact π.fpAt _) (π.fpAt _)
  have := hb.isDominant
  have hcl := birat_critical_closed π hd hn f hf hb x hc
  obtain ⟨z,hu',hz,hz'⟩ := nonclosed_in_open f U x hu
    (fun h => hc (qp_birat_smooth π hn f hf hb x h))
  let C : IrreducibleCloseds X := ⟨closure {z},isIrreducible_singleton.closure,isClosed_closure⟩
  have sub : (C : Set X) ⊆ f ⁻¹' {f x} :=
    closure_minimal (singleton_subset_iff.mpr hz) (hcl.preimage f.continuous)
  refine ⟨hcl,C,?_,Subset.antisymm (image_subset_iff.mpr sub)
    (singleton_subset_iff.mpr ⟨z,subset_closure rfl,hz⟩),⟨z,subset_closure rfl,hu'⟩⟩
  obtain ⟨y,hy,hyc⟩ := C.isClosed.exists_closed_singleton C.isIrreducible.nonempty
  let A : IrreducibleCloseds X := ⟨{y},isIrreducible_singleton,hyc⟩
  have lt : A < C := lt_of_le_not_ge (singleton_subset_iff.mpr hy) (by
    intro h
    have : z = y := h (show z ∈ C from subset_closure rfl)
    exact hz' (this.symm ▸ hyc))
  refine le_antisymm ?_ ((le_add_self : 1 ≤ height A + 1).trans (height_add_one_le lt))
  by_contra! h
  have h2 : 2 ≤ height C := (ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h
  let W : IrreducibleCloseds X := ⟨univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  have e := maximal_surface hd h2 (T := W) (subset_univ _)
  have hgen : genericPoint X ∈ C := e.symm ▸ (show genericPoint X ∈ W from trivial)
  have he : f (genericPoint X) = f x := sub hgen
  rw [fixes_generic f] at he
  have hg : IsClosed {genericPoint X} := he.symm ▸ hcl
  exact hz' ((show z = genericPoint X from
    (genericPoint_specializes z).mem_closed hg rfl).symm ▸ hg)

theorem birat_critical_curve (π : X ⟶ Sp K) [IsQuasiProjective π]
    (hd : topologicalKrullDim X ≤ 2) (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) (x : X) (hc : ¬ f.SmoothAt x) :
    IsClosed {f x} ∧ ∃ C : IrreducibleCloseds X, height C = 1 ∧ f '' (C : Set X) = {f x} := by
  obtain ⟨hy,C,hC,he,_⟩ := birat_critical_curve_in π hd hn f hf hb x hc ⊤ trivial
  exact ⟨hy,C,hC,he⟩

end DML
