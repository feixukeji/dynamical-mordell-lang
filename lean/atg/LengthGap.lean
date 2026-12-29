module
public import SurfaceColength
public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public noncomputable section
namespace DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem length_gap {R : Type} [CommRing R] (I J H : Ideal R) (h : I ≤ J)
    (a : R) (ha : a ∈ J) (hc : ∀ x : R, a*x ∈ I → x ∈ H) :
    Module.length R (R ⧸ J) + Module.length R (R ⧸ H) ≤ Module.length R (R ⧸ I) := by
  let g : (R ⧸ I) →ₗ[R] (R ⧸ J) := Submodule.factor h
  let f : R →ₗ[R] (R ⧸ I) := I.mkQ.comp (LinearMap.mulLeft R a)
  have hf : f.ker ≤ H := by
    intro x hx
    apply hc x
    change I.mkQ (a*x) = 0 at hx
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  have hfg : f.range ≤ g.ker := by
    rintro _ ⟨x,rfl⟩
    change (Submodule.Quotient.mk (a*x) : R ⧸ J) = 0
    exact (Submodule.Quotient.mk_eq_zero J).mpr (J.mul_mem_right x ha)
  let u : ↥f.range →ₗ[R] (R ⧸ H) :=
    (Submodule.factor hf).comp f.quotKerEquivRange.symm.toLinearMap
  have hu : Function.Surjective u :=
    (Submodule.factor_surjective hf).comp f.quotKerEquivRange.symm.surjective
  have hh : Module.length R (R ⧸ H) ≤ Module.length R ↥g.ker :=
    (Module.length_le_of_surjective u hu).trans
      (Module.length_le_of_injective (Submodule.inclusion hfg) (Submodule.inclusion_injective hfg))
  have he : Module.length R (R ⧸ I) =
      Module.length R ↥g.ker + Module.length R (R ⧸ J) :=
    Module.length_eq_add_of_exact g.ker.subtype g
      (Submodule.subtype_injective _) (Submodule.factor_surjective h) g.exact_subtype_ker_map
  rw [he, add_comm (Module.length R ↥g.ker)]
  exact add_le_add_right hh _

end DML.Ramification
