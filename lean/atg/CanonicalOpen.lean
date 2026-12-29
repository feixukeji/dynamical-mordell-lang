module

public import CanonicalEtale
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials
public import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs

/-! Nonnegative Kodaira dimension supplies an invariant open on
which every dominant endomorphism is étale. This avoids the
ramification intersection calculation in the minimal-surface step. -/
@[expose] public noncomputable section
namespace DML
open AlgebraicGeometry CategoryTheory Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [Smooth π] [IsProper π]

omit [CharZero K] in
theorem smooth_rank : ∃ n, SmoothN π n := by
  let n := π.rdim (genericPoint X)
  have h : SmoothN π n := by
    refine ⟨inferInstance,fun x => ?_⟩
    have e := (π.height_add_coheight x).trans (π.height_add_coheight (genericPoint X)).symm
    rw [← π.rdim_eq,← π.rdim_eq] at e
    exact_mod_cast WithBot.coe_eq_coe.mp e
  exact ⟨n,h⟩

theorem canonical_open (he : QEff (canonical π))
    (f : X ⟶ X) [IsDominant f] (hf : f ≫ π = π) :
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ (∀ x, f x ∈ U ↔ x ∈ U) ∧
      ∀ x ∈ U, f.EtaleAt x := by
  obtain ⟨n,h⟩ := smooth_rank π
  obtain ⟨m,hm,he⟩ := he
  let J := h.jacobian h hf
  have hj : X.atGen J ≠ 0 := (show IsUnit (X.atGen J) from
    h.isUnit_jacobian h hf (etale_generic π h f hf)).ne_zero
  have hr : (canonical π ^ m / f.lineMap (canonical π ^ m)).Reg (J ^ m) := by
    rw [map_pow,← div_pow]
    exact (h.reg_jacobian h hf).pow m
  obtain ⟨U,hu,hinv,hj'⟩ := factor_open π f hf _ he _ hr
    (by rw [map_pow]; exact pow_ne_zero _ hj)
  refine ⟨U,hu,hinv,fun y hy => etale_of_jacobian π h f hf y ?_⟩
  exact (isUnit_pow_iff hm.ne').mp (hj' y hy)

end DML
