module

public import GeneratedCurves

/-! Uniformity for all rational points, with the same two integers
for every starting point. The hypotheses concern the surface map
and a critical curve over the algebraic closure only. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Function Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Ramification Graph

variable {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [Smooth π] [GeometricallyIntegral π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hs : SmallBranch (Extension.baseMap π f hf (geomBase K)) d)

include dim hf ha hd hp hs

section
variable [CharZero K] (fg : (⊤ : IntermediateField ℚ K).FG)
include fg

theorem generated_uniform_support (Y : Set X) (hy : IsClosed Y) :
    Uniform f (rational π) Y := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have : IsProjective (geomπ π) := IsProjective.of_isPullback
    (IsPullback.of_hasPullback π (geomBase K)) inferInstance
  let g := Extension.baseMap π f hf (geomBase K)
  let j := geomProj π
  let q := geomπ π
  have hg : g ≫ q = q := Extension.over π f hf _
  have sq : IsPullback j g f j := Extension.square π f hf _
  have hdim := (Extension.dimension π (geomBase K) j q (.of_hasPullback ..)).trans dim
  have hj : IsAffineHom j := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback π (geomBase K)).flip (inferInstance : IsAffineHom (geomBase K))
  have ha' := ha.pull_affine j
  have hp' := pull_polarization j sq.w.symm hp
  obtain ⟨x,hx,hi,hself,M,hm,hsmall⟩ := hs
  have : IsFinite g := finite_of_wandering q hdim g hg ha' hd hp' hi
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have := IsProper.of_comp f π
  have := BiratReduction.quasi_finite_descend j g f sq
  have := IsFinite.of_isProper_of_locallyQuasiFinite f
  have : IsDominant f := by
    have e : f (genericPoint X) = genericPoint X :=
      full_height (rank_two π dim) ((height_image π f _).trans (generic_height dim))
    exact ⟨fun y => (genericPoint_specializes y).mem_closed isClosed_closure
      (subset_closure ⟨_,e⟩)⟩
  apply graph_criterion f _ (rational_map π f hf) dim.le (generated_ancestors fg π f hf ha hd hp) _ Y hy
  intro a hva step inj
  choose w hw hcl hlow using fun i => generated_vertex_lift π dim fg (hva i)
  have hinj : Function.Injective w := by
    intro i l h
    apply inj
    have e := j.surjective.preimage_injective
      ((hcl i).symm.trans ((congrArg (fun z => closure {z}) h).trans (hcl l)))
    exact (show IsGenericPoint (a i) (closure {a l}) from e).eq
      (show IsGenericPoint (a l) (closure {a l}) from rfl)
  have hstep (i) : g (w (i+1)) = w i := vertex_step π f hf (hcl _) (hcl _) (step i)
  apply exclude_prime_chain hdim g hg ha' hd hp' hx hi hself hm hsmall w hw hinj hstep hlow
  have eq (i : ℕ) : (⇑f)^[i] (a i) = a 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply,step,ih]
  apply tendsto_atTop.mpr
  intro B
  have small := generated_curves π fg dim f hf ha hd hp _ (hva 0) B.toNat
  filter_upwards [avoids_finite inj small] with l hl
  by_contra! h
  exact hl ⟨⟨hva l,l,eq l⟩,w l,hw l,hcl l,h.le.trans (by omega)⟩

theorem generated_polarized_uniform (Y : Set X) (hy : IsClosed Y) :
    ∃ a p : ℕ, 0 < p ∧ ∀ u : sectionsOf π, ∀ z : Sp K, ∀ n ≥ a,
      (⇑f)^[n+p] (u.val z) ∈ Y ↔ (⇑f)^[n] (u.val z) ∈ Y := by
  obtain ⟨a,p,hp',h⟩ := generated_uniform_support π dim f hf ha hd hp hs fg Y hy
  refine ⟨a,p,hp',fun u z => h _ ⟨⟨u.val⟩,u.property,?_⟩⟩
  exact congrArg u.val (Subsingleton.elim _ z)

end

variable [NumberField K]

theorem polarized_uniform_support (Y : Set X) (hy : IsClosed Y) :
    Uniform f (rational π) Y := by
  exact generated_uniform_support π dim f hf ha hd hp hs
    (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K)) Y hy

theorem polarized_uniform (Y : Set X) (hy : IsClosed Y) :
    ∃ a p : ℕ, 0 < p ∧ ∀ u : sectionsOf π, ∀ z : Sp K, ∀ n ≥ a,
      (⇑f)^[n+p] (u.val z) ∈ Y ↔ (⇑f)^[n] (u.val z) ∈ Y := by
  exact generated_polarized_uniform π dim f hf ha hd hp hs
    (IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.of_finiteType ℚ K)) Y hy

end DML
