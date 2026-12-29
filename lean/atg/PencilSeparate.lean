module

public import PencilTrace
public import PencilCount
public import DistinctSpecialization

/-! Specialize the splitting maps simultaneously at one closed point.
No base change of a pencil or choice of generic line is required. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {p : space K} {hc : IsClosed {p}} {f : space K ⟶ space K} {d : ℕ}
    (B : PencilBase f hc d) (c : NormalizedChain (base K) f)

theorem pencil_separates (h : Pencil f p d) (a : BaseTrace c B.b)
    (hv : ∀ i, AlongPencil B c i (a.v i)) (i : ℕ) : a.Separates d i := by
  intro D _ q _ u _ ho hi hs hall
  let r (j) := u j ≫ c.ν (i+1)
  have hr (j) : r j ≫ base K = q := by unfold r; rw [Category.assoc]; exact ho j
  have hg (j) : r j (genericPoint D) ≠ p := by
    unfold r
    rw [Scheme.Hom.comp_apply,(u j).genericPoint_map]
    exact prime_off_vertex c hc _
  obtain ⟨t,ht,hin,hne⟩ := distinct_specialization q r hi hr hc hg
  let x (j) : (punctured hc).toScheme := ⟨r j t,hne j⟩
  have hx : Function.Injective x := fun _ _ e => hin (congrArg (punctured hc).ι e)
  have ht' : IsClosed {x 0} := by
    have := IsProjective.isProper q
    have : IsProper (r 0 ≫ base K) := by rw [hr]; infer_instance
    have := IsProper.of_comp (r 0) (base K)
    have hy : IsClosed {r 0 t} := by rw [← image_singleton]; exact (r 0).isClosedMap _ ht
    have hh : (⇑(punctured hc).ι) ⁻¹' {r 0 t} = {x 0} := by
      ext z
      exact ⟨fun he => (punctured hc).ι.isEmbedding.injective
        (show (punctured hc).ι z = (punctured hc).ι (x 0) from he),
        fun he => congrArg (punctured hc).ι (show z = x 0 from he)⟩
    rw [← hh]
    exact hy.preimage (punctured hc).ι.continuous
  have eq (j) : r j ≫ f = r 0 ≫ f := by
    unfold r NormalizedChain.ν
    rw [Category.assoc (u j),Category.assoc (u 0),← c.comm,
      ← Category.assoc (u j),← Category.assoc (u 0),hs j 0]
  apply pencil_count B h x hx ht' (fun j =>
    congrArg (fun g : D ⟶ space K => g t) (eq j))
  intro j
  rw [← hv (i+1) (u j t) (x j) rfl,← hv (i+1) (u 0 t) (x 0) rfl]
  exact congrArg (fun g : D ⟶ source K => g t) (hall j 0)

end DML.ProjectivePlane
