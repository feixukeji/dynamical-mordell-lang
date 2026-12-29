module

public import SectionDynamics
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
public import Mathlib.RingTheory.Smooth.Field

/-! Jacobian criterion for an endomorphism of a smooth variety.
The generic smoothness argument adapts the stalk calculation in
OpenAI Math, Geo/Cycle/Count, Hom.etaleAt_generic (Apache 2.0). -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K)
    {n : ℕ} (h : SmoothN π n) (f : X ⟶ X) (hf : f ≫ π = π)

theorem formal_chart_dx {A B : Type} [CommRing A] [CommRing B]
    {P : Prelog A} {Q : Prelog B} {r : A →+* B} {φ : P.Hom Q r} (hφ : φ.IsStrict)
    (hr : r.FormallySmooth) (z : Fin n → B)
    (b : Module.Basis (Fin n) B (Diff.rel φ).Omega)
    (hb : ⇑b = (Diff.rel φ).dx ∘ z) : r.FormalChart z := by
  let _ := r.toAlgebra
  let E := Diff.relEquiv (A := A) hφ
  have hs : Algebra.FormallySmooth A B := hr
  apply RingHom.FormalChart.of_basis hs (b.map E.symm)
  intro i
  rw [Module.Basis.map_apply,LinearEquiv.symm_apply_eq,Diff.relEquiv_D]
  exact congrFun hb i

theorem chart_of_volume (x : X) (z : Fin n → X.Os x) (hu : IsUnit (h.volume x z)) :
    π.Chart x z := by
  have := h.smooth
  obtain ⟨b,hb⟩ := (h.cot.isUnit_volume_iff (cotangent.dx π x ∘ z)).mp hu
  exact ⟨π.fpAt x,formal_chart_dx (LogSch.unitsMap_strict π x) (π.smoothAt x).formal z b hb⟩

include h hf

theorem etale_of_jacobian (x : X) (hu : IsUnit (h.jacobian h hf x)) : f.EtaleAt x := by
  obtain ⟨z,hz⟩ := h.exists_chart (f x)
  have hv : IsUnit (h.volume x (f.mapOs x ∘ z)) := by
    rw [h.volume_pull h hf]
    exact hu.mul ((h.volume_chart hz).map _)
  have hc : (f ≫ π).Chart x (f.mapOs x ∘ z) := by
    rw [hf]
    exact chart_of_volume π h x _ hv
  exact hc.etaleAt_of_comp hz

theorem etale_generic [CharZero K] [AlgebraicGeometry.IsIntegral X] [IsDominant f] :
    f.EtaleAt (genericPoint X) := by
  have := h.smooth
  have : LocallyOfFinitePresentation (f ≫ π) := by rw [hf]; infer_instance
  have := IsFP.lfp_of_comp f π
  let x := genericPoint X
  let _ := X.fieldGeneric
  have hfield : IsField (X.Os (f x)) := by rw [show f x = x from fixes_generic f]; exact Field.toIsField _
  let _ := hfield.toField
  have hc : CharZero (X.Os x) := charZero_of_injective_ringHom π.spFn.injective
  have : CharZero (X.Os (f x)) := (f.mapOs x).charZero
  have hs : f.SmoothAt x := by
    let _ := (f.mapOs x).toAlgebra
    have : Algebra.EssFiniteType (X.Os (f x)) (X.Os x) := (f.fpAt x).essFiniteType
    exact ⟨f.fpAt x,Algebra.FormallySmooth.of_perfectField⟩
  refine Scheme.Hom.etaleAt_iff_rdim.mpr ⟨hs,?_⟩
  have he := hs.rdim_comp (π.smoothAt _)
  rw [hf,h.rdim,h.rdim] at he
  change f.rdim x = 0
  omega

end DML
