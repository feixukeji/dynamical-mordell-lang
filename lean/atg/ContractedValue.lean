module

public import BirationalNormal
public import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback

/-! On a surface, a non-quasi-finite fibre over a nongeneric
point must be over a closed point. In the birational case the
generic point lies in the isomorphism locus. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Order
open OAI.NumberTheory.Vojta.Geometry

theorem finite_t1_scheme (Y : Scheme.{0}) [NoetherianSpace Y] [T1Space Y] : Finite Y := by
  obtain ⟨C,hf,hc,hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (isClosed_univ (X := Y))
  have := hf.to_subtype
  apply Finite.of_surjective (fun c : C => (hi c c.property).genericPoint)
  intro y
  obtain ⟨U,hu,hy⟩ := he.le (mem_univ y)
  refine ⟨⟨U,hu⟩,?_⟩
  have h := (hi U hu).isGenericPoint_genericPoint (hc U hu)
  exact (h.specializes hy).mem_closed isClosed_singleton (mem_singleton _)
    |>.symm

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]

theorem surface_specialization (hd : topologicalKrullDim X ≤ 2) {x y : X} (h : x ⤳ y)
    (hx : x ≠ genericPoint X) (hy : ¬ IsClosed {y}) : x = y := by
  let A : IrreducibleCloseds X := ⟨closure {y},isIrreducible_singleton.closure,isClosed_closure⟩
  let B : IrreducibleCloseds X := ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
  have le : A ≤ B := specializes_iff_closure_subset.mp h
  rcases le.eq_or_lt with eq|lt
  · exact (IsGenericPoint.eq (x := x) (y := y) (S := closure {x}) rfl
      (congrArg (fun Z : IrreducibleCloseds X => (Z : Set X)) eq))
  obtain ⟨z,hz,hc⟩ := A.isClosed.exists_closed_singleton A.isIrreducible.nonempty
  let C : IrreducibleCloseds X := ⟨{z},isIrreducible_singleton,hc⟩
  have hca : C < A := lt_of_le_not_ge (singleton_subset_iff.mpr hz) (by
    intro hle
    have : y = z := hle (show y ∈ A from subset_closure rfl)
    exact hy (this.symm ▸ hc))
  have h1 : 1 ≤ height A := (le_add_self : 1 ≤ height C + 1).trans (height_add_one_le hca)
  have h2 : 2 ≤ height B := (add_le_add_left h1 1).trans (height_add_one_le lt)
  let W : IrreducibleCloseds X := ⟨univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  have eq := maximal_surface hd h2 (T := W) (subset_univ _)
  exact (hx (IsGenericPoint.eq
    (show IsGenericPoint x univ from congrArg (fun Z : IrreducibleCloseds X => (Z : Set X)) eq)
    (genericPoint_spec X))).elim

theorem quasi_at_nonclosed [JacobsonSpace X] (hd : topologicalKrullDim X ≤ 2)
    (f : X ⟶ X) [LocallyOfFiniteType f] [IsDominant f] (x : X)
    (hg : f x ≠ genericPoint X) (hc : ¬ IsClosed {f x}) : f.QuasiFiniteAt x := by
  let i := f.fiberι (f x)
  have hi (z) : f (i z) = f x := by
    have h : i z ∈ range (f.fiberι (f x)) := mem_range_self z
    rw [f.range_fiberι] at h
    exact h
  have : NoetherianSpace (f.fiber (f x)) := i.isEmbedding.isInducing.noetherianSpace
  have : T1Space (f.fiber (f x)) := by
    apply t1Space_iff_specializes_imp_eq.mpr
    intro z w h
    apply i.isEmbedding.injective
    apply surface_specialization hd (h.map i.continuous)
    · intro e
      exact hg ((hi z).symm.trans ((congrArg f e).trans (fixes_generic f)))
    · intro hcl
      have h' : IsClosed {f (i w)} := f.closePoints_subset_preimage_closedPoints
        (show i w ∈ closedPoints X from hcl)
      exact hc ((hi w) ▸ h')
  have := finite_t1_scheme (f.fiber (f x))
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
    (isClosed_compl_iff.mp (Set.toFinite ({f.asFiber x} : Set _)ᶜ).isClosed)

omit [AlgebraicGeometry.IsNoetherian X] in
theorem birat_critical_closed {K : Type} [Field K]
    (π : X ⟶ Sp K) [IsQuasiProjective π] (hd : topologicalKrullDim X ≤ 2)
    (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    (f : X ⟶ X) (hf : f ≫ π = π) (hb : Birat f) (x : X) (hc : ¬ f.SmoothAt x) :
    IsClosed {f x} := by
  have := qp_noetherian π
  have := IsQuasiProjective.isSeparated π
  have := IsQuasiProjective.locallyOfFiniteType π
  have := LocallyOfFiniteType.jacobsonSpace π
  have : IsSeparated (f ≫ π) := by rw [hf]; infer_instance
  have := IsSeparated.of_comp f π
  have : LocallyOfFinitePresentation π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation f := Scheme.Hom.fp_iff_forall_fpAt.mpr fun z =>
    Scheme.Hom.FPAt.of_comp (g := π) (by rw [hf]; exact π.fpAt _) (π.fpAt _)
  have := hb.isDominant
  by_contra h
  apply hc
  by_cases hg : f x = genericPoint X
  · let U := isoLocus f
    have hx : x ∈ f ⁻¹ᵁ U := show f x ∈ U from hg.symm ▸ Birat.genericPoint_mem_isoLocus hb
    have : IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f) := by
      rw [← morphismRestrict_ι]
      infer_instance
    exact Scheme.Hom.SmoothAt.of_open (((f ⁻¹ᵁ U).ι ≫ f).smoothAt ⟨x,hx⟩)
  · exact qp_birat_smooth π hn f hf hb x (quasi_at_nonclosed hd f x hg h)

end DML
