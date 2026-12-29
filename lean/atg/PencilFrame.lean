module

public import RadialDerivation
public import RadialParameters
public import PencilGerm
public import RadialPull
public import RadialPreimage

/-! Local equations of the pencil. All parameters and the Euler
operator are obtained from two independent hyperplanes. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}
open IsLocalRing

structure PencilFrame (p : space K) where
  a : Fin 3 → K
  b : Fin 3 → K
  vanish : ∀ z, (¬ IsUnit (linearSection a z) ∧ ¬ IsUnit (linearSection b z)) ↔ z = p
  independent : ∀ α β : K, α ≠ 0 ∨ β ≠ 0 → α • a + β • b ≠ 0
  gen : maximalIdeal ((space K).Os p) =
    Ideal.span {linearSection a p} ⊔ Ideal.span {linearSection b p}

namespace PencilFrame

theorem exists_frame (hc : IsClosed {p}) : Nonempty (PencilFrame p) := by
  obtain ⟨a,b,h,hi,hg⟩ := radial_parameters p hc
  exact ⟨⟨a,b,h,hi,hg⟩⟩

variable (u : PencilFrame p) (hc : IsClosed {p})

abbrev X := linearSection u.a p
abbrev Y := linearSection u.b p
abbrev form (α β : K) := linearSection (α • u.a + β • u.b)

omit [CharZero K] [IsAlgClosed K] in
theorem reg (α β : K) : (hyperplane K).Reg (u.form α β) :=
  Equations.reg_combination _ _ (PSpace.reg_relX _) _

omit [CharZero K] [IsAlgClosed K] in
theorem at_vertex (α β : K) :
    u.form α β p = (base K).spOs p α * u.X + (base K).spOs p β * u.Y :=
  linearSection_stalk_add_smul p u.a u.b α β

omit [CharZero K] in
theorem line {α β : K} (hne : α ≠ 0 ∨ β ≠ 0) :
    ∃ l : Line K, p ∈ l.carrier ∧ ∀ z, ¬ IsUnit (u.form α β z) ↔ z ∈ l.carrier := by
  obtain ⟨l,hl⟩ := Line.of_combination _ (u.independent _ _ hne)
  refine ⟨l,(hl p).mp ?_,hl⟩
  change ¬ IsUnit (u.form α β p)
  rw [u.at_vertex]
  have h := (u.vanish p).mpr rfl
  exact mem_nonunits_iff.mp ((maximalIdeal ((space K).Os p)).add_mem
    (Ideal.mul_mem_left _ _ (mem_nonunits_iff.mpr h.1))
    (Ideal.mul_mem_left _ _ (mem_nonunits_iff.mpr h.2)))

include hc

theorem simple {α β : K} (hne : α ≠ 0 ∨ β ≠ 0) :
    u.form α β p ∉ maximalIdeal ((space K).Os p)^2 := by
  obtain ⟨l,hl,he⟩ := u.line hne
  obtain ⟨m,hm,hne'⟩ := other_direction hc l hl
  exact section_not_square m l (Ne.symm hne') hc hm hl (u.reg _ _) he

theorem operator : ∃ D, Radial ((base K).spOs p) u.X u.Y D := by
  obtain ⟨D,hd,hc',hx,hy⟩ := radial_derivation p hc u.X u.Y u.gen
  obtain ⟨σ,_,hσ⟩ := exists_stalk_coefficient_retraction (base K) p hc
  exact ⟨D,u.gen,fun z => ⟨σ z,subtract_constant _ σ hσ z⟩,hd,hc',hx,hy⟩

end PencilFrame

end DML.ProjectivePlane
